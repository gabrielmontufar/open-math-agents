"""Translate the audited pair-weight statements into Lean proof obligations."""

from argparse import ArgumentParser
import json
from pathlib import Path

from six_hyperbola_certificate import PAIRS


def nat_list(values):
    return "[" + ", ".join(map(str, values)) + "]"


def row_literal(row):
    terms = ", ".join(f"({i}, {coefficient})" for i, coefficient in enumerate(row["row"]) if coefficient)
    return f"⟨{row['multiplier']}, [{terms}]⟩"


def product(index):
    a, b = PAIRS[index]
    return f"(x {a} * x {b})"


def product_one(index):
    a, b = PAIRS[index]
    return f"(six_product_one_le hone (a := {a}) (b := {b}) (by decide) (by decide))"


def expand_product_logs(indices):
    return ", ".join(f"Real.log_mul positive_{a}.ne' positive_{b}.ne'" for a, b in
                     dict.fromkeys(PAIRS[index] for index in indices))


def sign_premises(certificate):
    return [f"log_gap_{i}" if i < 5 else f"log_order_{i - 5}"
            for i, coefficient in enumerate(certificate["coefficients"]) if coefficient]


def comparison_proof(name, left, relation, right, indices, certificate):
    weights = ", ".join(sign_premises(certificate))
    expansions = expand_product_logs(indices)
    return [f"    have {name} : {left} {relation} {right} := by",
            f"      simp only [{expansions}] <;> linarith only [{weights}]"]


def inequalities_for_row(row, ties):
    reason = row["reason"]
    kind = reason["type"]
    if kind == "product_order":
        a, b = reason["pairs"]
        return [*comparison_proof("order", f"Real.log {product(a)}", "<", f"Real.log {product(b)}",
                                  [a, b], reason["order"]),
                f"    have weight := pairLogWeight_lt_of_log {product_one(a)} {product_one(b)} order"]
    if kind == "increment":
        a, b, c, d = reason["pairs"]
        base_strict = any(reason["base"]["coefficients"])
        ratio_strict = any(reason["ratio"]["coefficients"])
        base = "base.le" if base_strict else "base"
        ratio = "ratio.le" if ratio_strict else "ratio"
        strict = "Or.inl base" if base_strict else "Or.inr ratio"
        return [*comparison_proof("interval", f"Real.log {product(a)}", "<", f"Real.log {product(b)}",
                                  [a, b], reason["interval"]),
                *comparison_proof("base", f"Real.log {product(a)}", "<" if base_strict else "≤",
                                  f"Real.log {product(c)}", [a, c], reason["base"]),
                *comparison_proof("ratio", f"Real.log {product(b)} - Real.log {product(a)}",
                                  "<" if ratio_strict else "≤", f"Real.log {product(d)} - Real.log {product(c)}",
                                  [a, b, c, d], reason["ratio"]),
                f"    have weight := pairLogWeight_increment_of_logs {product_one(a)} {product_one(b)}",
                f"      {product_one(c)} {product_one(d)} interval {base} {ratio} ({strict})"]
    a, b, c, d, apex, other = ties[reason["tie"]]
    if kind == "tie":
        lower, higher, at = (a, d), (b, c), apex
        proof = [f"    have h : Real.log (codedScore x (sortCode {at} {lower[0]} {lower[1]})) =",
                 f"        Real.log (codedScore x (sortCode {at} {higher[0]} {higher[1]})) :=",
                 f"      congrArg Real.log tied_{reason['tie']}"]
    else:
        lower, higher = ((b, c), (a, d)) if other < apex else ((a, d), (b, c))
        at = other
        proof = [f"    have crossing : codedScore x (sortCode {at} {lower[0]} {lower[1]}) <",
                 f"        codedScore x (sortCode {at} {higher[0]} {higher[1]}) :=",
                 f"      facts ⟨sortCode {at} {lower[0]} {lower[1]}, sortCode {at} {higher[0]} {higher[1]}, true⟩",
                 "        (by decide +kernel)",
                 f"    have h := Real.log_lt_log (codedScore_pos_at_six hone (a := {lower[0]})",
                 f"      (b := {lower[1]}) (s := {at}) (by decide) (by decide) (by decide)) crossing"]
    return [*proof, f"    rw [log_codedScore_at_six hone (a := {lower[0]}) (b := {lower[1]}) (s := {at})",
            f"      (by decide) (by decide) (by decide), log_codedScore_at_six hone (a := {higher[0]})",
            f"      (b := {higher[1]}) (s := {at}) (by decide) (by decide) (by decide)] at h",
            "    have weight := h"]


def pattern_proof(record, ordinal):
    pattern = record["pattern"]
    ties = record["ties"]
    apices = nat_list(tie[4] for tie in ties)
    signs = {i for row in record["strict"] for certificate in row["reason"].values()
             if isinstance(certificate, dict)
             for i, coefficient in enumerate(certificate["coefficients"]) if coefficient}
    needed_ties = {i - 5 for i in signs if i >= 5} | {row["reason"]["tie"] for row in record["equal"]}
    lines = ["import SixPointPairSemantics", "import SixPointWeightSoundness", "import Mathlib.Tactic.Linarith",
             "", "namespace RichHyperbola", "",
             "set_option maxHeartbeats 6000000 in", f"theorem weights_reject_pattern_{pattern} {{x : ℕ → ℝ}}",
             "    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)",
             f"    (facts : follows (· < ·) (codedScore x) (candidateEdges {apices})) : False := by"]
    lines.extend(f"  have positive_{i} : 0 < x {i} := zero_lt_one.trans_le (hone {i} (by decide))" for i in range(6))
    for i in sorted(signs & set(range(5))):
        lines.extend([f"  have log_gap_{i} : 0 < Real.log (x {i + 1}) - Real.log (x {i}) :=",
                      f"    sub_pos.mpr (Real.log_lt_log positive_{i}",
                      f"      (increasing (i := {i}) (j := {i + 1}) (by decide) (by decide)))"])
    for i in sorted(needed_ties):
        a, b, c, d, apex, _ = ties[i]
        lines.extend([f"  have tied_{i} : EqualAt (codedScore x) {a} {b} {c} {d} {apex} :=",
                      f"    facts ⟨sortCode {apex} {a} {d}, sortCode {apex} {b} {c}, false⟩ (by decide +kernel)"])
        if i + 5 in signs:
            lines.extend([f"  have log_order_{i} : 0 < (Real.log (x {b}) + Real.log (x {c})) -",
                          f"      (Real.log (x {a}) + Real.log (x {d})) := by",
                          "    have order := log_product_order_of_coded_tie increasing hone",
                          f"      (a := {a}) (b := {b}) (c := {c}) (d := {d}) (s := {apex}) (by decide) (by decide)",
                          f"      (by decide) (by decide) (by decide) tied_{i}",
                          f"    rw [Real.log_mul positive_{a}.ne' positive_{d}.ne', Real.log_mul positive_{b}.ne' positive_{c}.ne'] at order",
                          "    exact sub_pos.mpr order"])
    for kind in ("strict", "equal"):
        for i, row in enumerate(record[kind]):
            value = f"({row_literal(row)} : PairWeightRow).unscaledValue (sixPairWeightValues x)"
            statement = f"0 < {value}" if kind == "strict" else f"{value} = 0"
            lines.extend([f"  have {kind}_{i} : {statement} := by", *inequalities_for_row(row, ties),
                          "    simp (failIfUnchanged := false) only [mul_comm] at weight",
                          "    simp [PairWeightRow.unscaledValue, sixPairWeightValues, sixIndexPair, mul_comm] <;>",
                          "      linarith only [weight]"])
    lines.extend([f"  let certificate : PairWeightWitness := sixPointPairWeightWitnesses[{ordinal}]'(by decide)",
                  "  apply certificate.contradiction (sixPairWeightValues x) (by decide +kernel)"])
    for kind in ("strict", "equal"):
        members = record[kind]
        lines.append("  · intro row member")
        lines.append(f"    change row ∈ [{', '.join(map(row_literal, members))}] at member")
        if members:
            alternatives = " | ".join("rfl" for _ in members)
            lines.extend(["    simp only [List.mem_cons, List.not_mem_nil, or_false] at member",
                          f"    rcases member with {alternatives} <;> assumption"])
        else:
            lines.append("    exact (List.not_mem_nil member).elim")
    lines.extend(["", "end RichHyperbola", ""])
    return "\n".join(lines)


def assemble(records):
    imports = "\n".join(f"import SixPointWeightCase{record['pattern']:02d}" for record in records)
    apices = [nat_list(tie[4] for tie in record["ties"]) for record in records]
    alternatives = " | ".join("rfl" for _ in records)
    cases = "\n".join(f"  · exact weights_reject_pattern_{record['pattern']} increasing hone facts"
                      for record in records)
    return f"""{imports}

namespace RichHyperbola

def weightedCandidates : List (List Nat) :=
  [{', '.join(apices)}]

theorem weight_patterns_exhausted {{x : ℕ → ℝ}}
    (increasing : ∀ {{i j}}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {{apices : List Nat}} (facts : follows (· < ·) (codedScore x) (candidateEdges apices))
    (member : apices ∈ weightedCandidates) : False := by
  simp only [weightedCandidates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with {alternatives}
{cases}

#print axioms weight_patterns_exhausted

end RichHyperbola
"""


def main():
    parser = ArgumentParser()
    parser.add_argument("input", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    records = json.loads(args.input.read_bytes())["patterns"]
    if len(records) != 41 or len({record["pattern"] for record in records}) != 41:
        raise ValueError("Expected 41 distinct weight witnesses")
    args.directory.mkdir(parents=True, exist_ok=True)
    files = []
    for ordinal, record in enumerate(records):
        name = f"SixPointWeightCase{record['pattern']:02d}"
        (args.directory / f"{name}.lean").write_text(pattern_proof(record, ordinal), encoding="utf-8", newline="\n")
        files.append(name)
    (args.directory / "SixPointAllWeightCases.lean").write_text(assemble(records), encoding="utf-8", newline="\n")
    (args.directory / "weight-case-modules.txt").write_text("\n".join(files) + "\n", encoding="utf-8", newline="\n")
    print(f"Generated Lean sources for {len(files)} weight cases and their common theorem.")


if __name__ == "__main__":
    main()
