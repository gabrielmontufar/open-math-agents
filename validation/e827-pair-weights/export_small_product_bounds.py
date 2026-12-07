"""Translate the twelve integer gap bounds into Lean case proofs."""

from argparse import ArgumentParser
import json
from pathlib import Path

from export_pair_weight_proofs import nat_list
from six_point_gap_bounds_data import verify_gap_bounds


def logarithm(index):
    return f"Real.log (x {index})"


def log_case(index, pattern, numerator, denominator, ties):
    apices = nat_list(tie[4] for tie in pattern)
    lines = ["import SixPointSmallProduct", "import Mathlib.Tactic.ByContra", "", "namespace RichHyperbola", "",
             "set_option maxHeartbeats 6000000 in", f"theorem small_product_for_pattern_{index} {{x : ℕ → ℝ}}",
             "    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)",
             f"    (facts : follows (· < ·) (codedScore x) (candidateEdges {apices})) :",
             f"    (x 0*x 1)*{numerator} < {denominator} := by", "  by_contra! contrary"]
    lines.extend(f"  have positive_{i} : 0 < x {i} := zero_lt_one.trans_le (hone {i} (by decide))" for i in range(6))
    proof_inputs = []
    for i in range(5):
        proof_inputs.append(f"log_gap_{i}")
        lines.extend([f"  have log_gap_{i} : 0 < {logarithm(i + 1)} - {logarithm(i)} :=",
                      f"    sub_pos.mpr (Real.log_lt_log positive_{i}",
                      f"      (increasing (i := {i}) (j := {i + 1}) (by decide) (by decide)))"])
    for i, (a, b, c, d, s, positive, negative) in enumerate(ties):
        if not (positive or negative):
            continue
        gap = f"({logarithm(b)} + {logarithm(c)} - ({logarithm(a)} + {logarithm(d)}))"
        left = f"({logarithm(b)} - {logarithm(a)})"
        bounds = f"(a := {a}) (b := {b}) (c := {c}) (d := {d}) (s := {s})"
        lines.extend([f"  have tied_{i} : EqualAt (codedScore x) {a} {b} {c} {d} {s} :=",
                      f"    facts ⟨sortCode {s} {a} {d}, sortCode {s} {b} {c}, false⟩ (by decide +kernel)",
                      f"  have difference_{i} : 0 < {gap} := by",
                      f"    have order := log_product_order_of_coded_tie increasing hone {bounds}",
                      f"      (by decide) (by decide) (by decide) (by decide) (by decide) tied_{i}",
                      f"    rw [Real.log_mul positive_{a}.ne' positive_{d}.ne', Real.log_mul positive_{b}.ne' positive_{c}.ne'] at order",
                      "    exact sub_pos.mpr order"])
        proof_inputs.append(f"difference_{i}")
        if positive:
            lines.extend([f"  have tie_bound_{i} := tied_six_log_gap_bound increasing hone {bounds}",
                          f"    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) tied_{i}",
                          f"  rw [Real.log_mul positive_{a}.ne' positive_{d}.ne', Real.log_mul positive_{b}.ne' positive_{c}.ne'] at tie_bound_{i}",
                          f"  have bound_{i} : {denominator} * {gap} < {numerator} * {left} := by",
                          f"    have h₁ := mul_le_mul_of_nonneg_right contrary difference_{i}.le",
                          f"    have h₂ := mul_lt_mul_of_pos_right tie_bound_{i} (by norm_num : (0 : ℝ) < {numerator})",
                          "    nlinarith only [h₁, h₂]"])
            proof_inputs.append(f"bound_{i}")
    lines.extend([f"  linarith only [{', '.join(proof_inputs)}]", "", "end RichHyperbola", ""])
    return "\n".join(lines)


def assemble(records, patterns):
    imports = "\n".join(f"import SixPointSmallProductCase{index:02d}" for index, *_ in records)
    apices = {index: nat_list(tie[4] for tie in patterns[index - 1]) for index, *_ in records}
    bounded = ", ".join(apices.values())
    alternatives = " | ".join("rfl" for _ in records)
    proofs = []
    for index, _, _, _ in records:
        proofs.extend([f"  · have h := small_product_for_pattern_{index} increasing hone facts",
                       "    norm_num [shapeScaleCap]",
                       "    linarith only [h]"])
    return f"""{imports}

namespace RichHyperbola

def scaleBoundedCandidates : List (List Nat) := [{bounded}]

noncomputable def shapeScaleCap (apices : List Nat) : ℝ :=
  if apices = {apices[18]} ∨ apices = {apices[56]} then 3 else 8/3

theorem small_product_bound_for_residual_cases {{x : ℕ → ℝ}}
    (increasing : ∀ {{i j}}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {{apices : List Nat}} (facts : follows (· < ·) (codedScore x) (candidateEdges apices))
    (member : apices ∈ scaleBoundedCandidates) : x 0*x 1 < shapeScaleCap apices := by
  simp only [scaleBoundedCandidates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with {alternatives}
{chr(10).join(proofs)}

#print axioms small_product_bound_for_residual_cases

end RichHyperbola
"""


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    source = root / "SixPointGapBounds.lean"
    systems = json.loads((root / "six-point-remaining-systems.json").read_bytes())["systems"]
    records = verify_gap_bounds(source, systems)
    patterns = [[tuple(tie) for tie in item["ties"]]
                for item in json.loads((root / "six-hyperbola-certificate.json").read_bytes())]
    args.directory.mkdir(parents=True, exist_ok=True)
    names = []
    for index, numerator, denominator, terms in records:
        name = f"SixPointSmallProductCase{index:02d}"
        (args.directory / f"{name}.lean").write_text(log_case(index, patterns[index - 1], numerator, denominator, terms),
                                                    encoding="utf-8", newline="\n")
        names.append(name)
    (args.directory / "SixPointResidualScaleBounds.lean").write_text(assemble(records, patterns), encoding="utf-8", newline="\n")
    (args.directory / "small-product-modules.txt").write_text("\n".join(names) + "\n", encoding="utf-8", newline="\n")
    print(f"Generated {len(names)} small-product bounds attached to their checked tie lists.")


if __name__ == "__main__":
    main()
