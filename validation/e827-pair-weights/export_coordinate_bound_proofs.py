"""Attach the audited coordinate bounds to their exact radius-score hypotheses."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from math import lcm
from pathlib import Path

from export_pair_weight_proofs import nat_list
from six_point_coordinate_bounds import log_limits, verify_bounds
from six_point_gap_bounds_data import verify_gap_bounds


def rational_text(value):
    value = Fraction(value)
    if value.denominator == 1:
        return f"({value.numerator} : ℝ)"
    return f"(({value.numerator} : ℝ)/{value.denominator})"


def updates_for_step(i, case, step, cap, known, upper_facts):
    target, value, weights = step
    weights = list(map(Fraction, weights))
    scale = lcm(*(w.denominator for w in weights))
    powers = [int(scale*w) for w in weights]
    limits = log_limits(case, [entry[0] if entry else None for entry in known])
    lines = []
    facts = ["zero_log", *(f"log_gap_{j}" for j in range(5))]
    factors = []
    if powers[0]:
        facts.append("first_product_log")
        factors.append((cap, powers[0]))
    for k, power in enumerate(powers[1:7]):
        if not power:
            continue
        a, b, c, d, s = case["equations"][k]["tie"]
        marker = (k, limits[k + 1])
        if marker not in upper_facts:
            name = f"ratio_upper_{i}_{k}"
            upper_facts[marker] = name
            limit = rational_text(limits[k + 1])
            lines.extend([f"  have majorant_{i}_{k} : 2-(x {b})⁻¹ ≤ {limit} := by"])
            if known[b] is None:
                lines.append("    exact sub_le_self _ (by positivity)")
            else:
                bound, proof_name = known[b]
                bound = rational_text(bound)
                lines.extend([f"    have inv_order : {bound}⁻¹ < (x {b})⁻¹ := by",
                              f"      simpa only [one_div] using one_div_lt_one_div_of_lt positive_{b} {proof_name}",
                              f"    rw [show {limit} = 2-{bound}⁻¹ by norm_num]",
                              "    linarith only [inv_order]"])
            lines.extend([f"  have {name} := tied_log_ratio_upper increasing hone (a := {a}) (b := {b})",
                          f"    (c := {c}) (d := {d}) (s := {s}) (by decide) (by decide) (by decide)",
                          f"    (by decide) (by decide) tied_{k} majorant_{i}_{k}",
                          f"  rw [Real.log_mul positive_{b}.ne' positive_{c}.ne', Real.log_mul positive_{a}.ne' positive_{d}.ne'] at {name}"])
        facts.append(upper_facts[marker])
        factors.append((limits[k + 1], power))
    facts.extend(f"ratio_positive_{k}" for k, power in enumerate(powers[7:]) if power)
    factor_text = "[" + ", ".join(f"({rational_text(q)}, {n})" for q, n in factors) + "]"
    alternatives = " | ".join("rfl" for _ in factors)
    bound = rational_text(value)
    lines.extend([f"  have numeric_{i} := weighted_logs_of_product_le {factor_text}",
                  "    (by",
                  "      intro t ht",
                  "      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht",
                  f"      rcases ht with {alternatives} <;> norm_num)",
                  f"    (target := {bound}) (exponent := {scale}) (by norm_num [List.map_cons, List.prod_cons])",
                  f"  norm_num [List.map_cons, List.sum_cons] at numeric_{i}",
                  f"  have coordinate_{i} : x {target} < {bound} := by",
                  f"    apply (Real.log_lt_log_iff positive_{target} (by norm_num : 0 < {bound})).1",
                  f"    linarith only [{', '.join(facts)}, numeric_{i}]"])
    known[target] = (Fraction(value), f"coordinate_{i}")
    return lines


def coordinate_proof(case, record, limits, pattern, cap_num, cap_den):
    index = case["pattern"]
    apices = nat_list(tie[4] for tie in pattern)
    cap = Fraction(cap_den, cap_num)
    cap_text = rational_text(cap)
    conclusion = " ∧\n      ".join(f"x {i} < {rational_text(value)}" for i, value in enumerate(limits))
    lines = ["import SixPointCoordinateLog", f"import SixPointSmallProductCase{index:02d}",
             "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.NormNum", "import Mathlib.Tactic.Positivity",
             "", "namespace RichHyperbola", "", "set_option maxHeartbeats 8000000 in",
             f"theorem coordinate_bounds_for_pattern_{index} {{x : ℕ → ℝ}}",
             "    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)",
             f"    (facts : follows (· < ·) (codedScore x) (candidateEdges {apices})) :",
             f"    {conclusion} := by"]
    lines.extend(f"  have positive_{i} : 0 < x {i} := zero_lt_one.trans_le (hone {i} (by decide))" for i in range(6))
    lines.append("  have zero_log := Real.log_nonneg (hone 0 (by decide))")
    for i in range(5):
        lines.extend([f"  have log_gap_{i} : 0 < Real.log (x {i + 1}) - Real.log (x {i}) :=",
                      f"    sub_pos.mpr (Real.log_lt_log positive_{i}",
                      f"      (increasing (i := {i}) (j := {i + 1}) (by decide) (by decide)))"])
    lines.extend([f"  have first_product_log : Real.log (x 0) + Real.log (x 1) < Real.log {cap_text} := by",
                  f"    have hb := small_product_for_pattern_{index} increasing hone facts",
                  f"    have product : x 0*x 1 < {cap_text} := by norm_num <;> linarith only [hb]",
                  "    have hl := Real.log_lt_log (mul_pos positive_0 positive_1) product",
                  "    rwa [Real.log_mul positive_0.ne' positive_1.ne'] at hl"])
    for k, eq in enumerate(case["equations"]):
        a, b, c, d, s = eq["tie"]
        lines.extend([f"  have tied_{k} : EqualAt (codedScore x) {a} {b} {c} {d} {s} :=",
                      f"    facts ⟨sortCode {s} {a} {d}, sortCode {s} {b} {c}, false⟩ (by decide +kernel)",
                      f"  have ratio_positive_{k} : 0 < (Real.log (x {b}) + Real.log (x {c})) -",
                      f"      (Real.log (x {a}) + Real.log (x {d})) := by",
                      f"    have hl := log_product_order_of_coded_tie increasing hone (a := {a}) (b := {b})",
                      f"      (c := {c}) (d := {d}) (s := {s}) (by decide) (by decide) (by decide)",
                      f"      (by decide) (by decide) tied_{k}",
                      f"    rw [Real.log_mul positive_{a}.ne' positive_{d}.ne', Real.log_mul positive_{b}.ne' positive_{c}.ne'] at hl",
                      "    exact sub_pos.mpr hl"])
    known = [None] * 6
    upper_facts = {}
    for i, step in enumerate(record["steps"]):
        lines.extend(updates_for_step(i, case, step, cap, known, upper_facts))
    lines.extend([f"  exact ⟨{', '.join(name for _, name in known)}⟩",
                  "", f"#print axioms coordinate_bounds_for_pattern_{index}", "", "end RichHyperbola", ""])
    return "\n".join(lines)


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    systems = json.loads((root / "six-point-remaining-systems.json").read_bytes())["systems"]
    patterns = json.loads((root / "six-hyperbola-certificate.json").read_bytes())
    gap_bounds = {i: (n, d) for i, n, d, _ in verify_gap_bounds(root / "SixPointGapBounds.lean", systems)}
    records = json.loads((root / "six-point-coordinate-bounds.json").read_bytes())
    verified = verify_bounds(systems, records)
    systems_by_index = {case["pattern"]: case for case in systems}
    args.directory.mkdir(parents=True, exist_ok=True)
    modules = []
    for record in records:
        index = record["pattern"]
        modules.append(f"SixPointCoordinateBoundCase{index:02d}")
        case_proof = coordinate_proof(systems_by_index[index], record, verified[index],
                                      patterns[index - 1]["ties"], *gap_bounds[index])
        (args.directory / f"{modules[-1]}.lean").write_text(case_proof, encoding="utf-8", newline="\n")
    (args.directory / "coordinate-bound-modules.txt").write_text("\n".join(modules) + "\n", encoding="utf-8", newline="\n")
    print(f"Generated {len(modules)} coordinate-bound cases from {sum(len(r['steps']) for r in records)} checked updates.")


if __name__ == "__main__":
    main()
