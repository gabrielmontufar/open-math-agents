"""Connect each sparse refutation to the geometry of its tied quartets."""

from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path
import re

from export_coordinate_bound_proofs import rational_text
from export_pair_weight_proofs import nat_list
from export_shape_row_identities import CUBIC_ROW, PRODUCT_ROW
from six_point_coordinate_bounds import verify_bounds
from six_point_gap_bounds_data import verify_gap_bounds


def frac(value):
    return rational_text(value)


def tie_facts(equations):
    result = []
    for i, eq in enumerate(equations):
        a, b, c, d, s = eq["tie"]
        scale_rules = ", ".join(f"scale_back {j} {j} (by decide)" for j in sorted({a, b, c, d, s}))
        quartet_rules = ", ".join(f"scale_back {j} {j} (by decide)" for j in (a, b, c, d))
        result.extend([
            f"  have tied_{i} : EqualAt (codedScore x) {a} {b} {c} {d} {s} :=",
            f"    facts ⟨sortCode {s} {a} {d}, sortCode {s} {b} {c}, false⟩ (by decide +kernel)",
            f"  have radius_tie_{i} : radiusScore (x {a}) (x {d}) (x {s}) = radiusScore (x {b}) (x {c}) (x {s}) := by",
            f"    simpa only [EqualAt, codedScore_at_apex x (a := {a}) (b := {d}) (p := {s})",
            f"      (by decide) (by decide) (by decide), codedScore_at_apex x (a := {b}) (b := {c}) (p := {s})",
            f"      (by decide) (by decide) (by decide)] using tied_{i}",
            f"  have normalized_tie_{i} : radiusScore (x 0*y {a}) (x 0*y {d}) (x 0*y {s}) =",
            f"      radiusScore (x 0*y {b}) (x 0*y {c}) (x 0*y {s}) := by",
            f"    simpa only [{scale_rules}] using radius_tie_{i}",
            f"  have shape_order_{i} : y {a}*y {d} < y {b}*y {c} := by",
            f"    have order := outer_product_lt_of_tie (hone {a} (by decide))",
            f"      (increasing (i := {a}) (j := {b}) (by decide) (by decide))",
            f"      (increasing (i := {b}) (j := {c}) (by decide) (by decide))",
            f"      (increasing (i := {c}) (j := {d}) (by decide) (by decide)) (hone {s} (by decide)) radius_tie_{i}",
            f"    have scaled : (x 0)^2*(y {a}*y {d}) < (x 0)^2*(y {b}*y {c}) := by",
            f"      rw [sq, ← mul_mul_mul_comm (x 0) (y {a}) (x 0) (y {d}),",
            f"        ← mul_mul_mul_comm (x 0) (y {b}) (x 0) (y {c})]",
            f"      simpa only [{quartet_rules}] using order",
            "    exact lt_of_mul_lt_mul_left scaled (sq_nonneg (x 0))",
            f"  have shape_bounds_{i} := tie_shape_ratio_and_difference (t := x 0) (a := y {a}) (b := y {b})",
            f"    (c := y {c}) (d := y {d}) (s := y {s}) (hone 0 (by decide)) (y_positive {a})",
            f"    (y_increasing (a := {a}) (b := {b}) (by decide))",
            f"    (y_increasing (a := {b}) (b := {c}) (by decide))",
            f"    (y_increasing (a := {c}) (b := {d}) (by decide))",
            f"    (by rw [scale_back {a} {a} (by decide)]; exact hone {a} (by decide))",
            f"    (by rw [scale_back {s} {s} (by decide)]; exact hone {s} (by decide)) normalized_tie_{i}",
        ])
    return result


def shape_row_proof(label, model, cap, interval, caps):
    if label in ("shape bound", "interval shape bound"):
        bound = cap if label == "shape bound" else interval[1]
        cert = "product_cap" if label == "shape bound" else "band_upper"
        auxiliary = f"y_first_le_product.trans {cert}"
    elif match := re.fullmatch(r"coordinate ([0-5]) bound", label):
        index = int(match[1])
        bound = caps[index]
        auxiliary = f"(y_le_original {index}).trans coordinate_{index}.le"
    else:
        return comparison_row_proof(label, model)
    denominator = bound.denominator
    if denominator == 1:
        return ["    apply sub_nonneg.mpr", f"    simpa only [one_mul] using ({auxiliary})"]
    return ["    apply sub_nonneg.mpr",
            f"    simpa only [mul_comm] using (le_div_iff₀ (by norm_num : (0 : ℝ) < {denominator})).1",
            f"      ({auxiliary})"]


def comparison_row_proof(label, model):
    product = PRODUCT_ROW.fullmatch(label)
    if product:
        i, _ = model[product[1]]
        kind = product[2]
        if kind == "order":
            return [f"    exact sub_nonneg.mpr shape_order_{i}.le"]
        return [f"    exact (shape_bounds_{i}.{1 if kind == 'ratio' else 2}).le"]
    match = CUBIC_ROW.fullmatch(label)
    if not match:
        raise ValueError(f"No geometric proof template for {label}")
    a, b, c, d = map(int, match[1])
    i, s = model[match[1]]
    k = int(match[2])
    kind = match[3]
    args = (f"(t := x 0) (a := y {a}) (b := y {b}) (c := y {c}) (d := y {d}) "
            f"(s := y {s}) (k := y {k})")
    positives = f"(y_positive {a}) (y_positive {b}) (y_positive {c}) (y_positive {d}) (y_positive {s})"
    if kind == "scale 1":
        return [f"    exact clearedShapeCubic_lower {args} {positives} positive_0 shape_order_{i}",
                f"      zero_lt_one one_le_scale (y_positive {k}) (y_increasing.monotone (by decide)) normalized_tie_{i}"]
    lines = ["    apply shapeCubicNumerator_nonneg (by positivity)" if kind == "interval lower"
             else "    apply shapeCubicNumerator_neg_nonneg (by positivity)"]
    if kind == "interval lower":
        lines.extend([f"    exact clearedShapeCubic_lower {args} {positives} positive_0 shape_order_{i}",
                      f"      (by positivity) (by simpa only [div_div, one_mul] using band_scale_lower) (y_positive {k})",
                      f"      (y_increasing.monotone (by decide)) normalized_tie_{i}"])
    else:
        upper = "scale_upper" if kind == "scale upper" else "band_scale_upper"
        lines.extend([f"    exact clearedShapeCubic_upper {args} {positives} positive_0 shape_order_{i}",
                      f"      (by simpa only [div_div, one_mul] using {upper}) (y_increasing.monotone (by decide)) normalized_tie_{i}"])
    return lines


def feasibility_module(namespace, certificate, system, caps, cap, pattern):
    index = certificate["pattern"]
    interval = certificate.get("product_interval")
    if interval is not None:
        interval = tuple(map(Fraction, interval))
    apices = nat_list(tie[4] for tie in pattern)
    labels = list(dict.fromkeys(label for label, _, _ in certificate["terms"]))
    by_quartet = {"".join(map(str, eq["tie"][:4])): (n, eq["tie"][4]) for n, eq in enumerate(system["equations"])}
    lines = [f"import {namespace}RowIdentities",
             f"import SixPointCoordinateBoundCase{index:02d}", "import SixPointShapeBounds",
             "import Mathlib.Tactic.IntervalCases", "import Mathlib.Tactic.Linarith", "import Mathlib.Tactic.Positivity", "",
             "open Erdos827Shape RichHyperbola", "", f"namespace {namespace}", "",
             "set_option maxHeartbeats 10000000 in",
             "theorem contradict_geometry {x : ℕ → ℝ}",
             "    (refute : ∀ (z : Fin 5 → ℝ), (∀ i, 0 < z i) →",
             "      (∀ i (hi : i < rows.size), 0 ≤ eval z rows[i]) → False)",
             "    (increasing : ∀ {i j}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)",
             f"    (facts : follows (· < ·) (codedScore x) (candidateEdges {apices}))"]
    if interval is not None:
        lines.append(f"    (band_lower : {frac(interval[0])} ≤ x 0*x 1) (band_upper : x 0*x 1 ≤ {frac(interval[1])})")
    lines.extend(["    : False := by",
                  "  let xf : Fin 6 → ℝ := fun i => x i.val",
                  "  let z := normalizedGaps xf",
                  "  let y := coordinatesFromGaps z",
                  "  have positive_0 : 0 < x 0 := zero_lt_one.trans_le (hone 0 (by decide))",
                  "  have positive (i : Fin 6) : 0 < x i.val := zero_lt_one.trans_le (hone i.val i.isLt)",
                  "  have ordered : StrictMono xf := fun i j h => increasing h j.isLt",
                  "  have y_div (i : Fin 6) : y i = x i.val/x 0 :=",
                  "    coordinatesFromGaps_normalized (x := xf) positive_0.ne' i",
                  "  have y_positive (i : Fin 6) : 0 < y i := by",
                  "    rw [y_div]",
                  "    exact div_pos (positive i) positive_0",
                  "  have y_one_pos := y_positive 1",
                  "  have y_increasing : StrictMono y := by",
                  "    intro i j h",
                  "    rw [y_div, y_div]",
                  "    exact div_lt_div_of_pos_right (increasing h j.isLt) positive_0",
                  "  have scale_back (i : Fin 6) (n : ℕ) (hn : i.val = n) : x 0*y i = x n :=",
                  "    (normalizedCoordinates_scale_back (x := xf) positive_0.ne' i).trans (congrArg x hn)",
                  "  have one_le_scale : 1 ≤ (x 0)^2 := by",
                  "    have h := hone 0 (by decide)",
                  "    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ x 0+1)]",
                  "  have first_product : x 0*x 1 = (x 0)^2*y 1 :=",
                  "    first_product_as_shape (x := xf) positive_0.ne'",
                  "  have y_first_le_product : y 1 ≤ x 0*x 1 := by",
                  "    rw [first_product]",
                  "    simpa only [one_mul] using mul_le_mul_of_nonneg_right one_le_scale (y_positive 1).le",
                  "  have y_le_original (i : Fin 6) : y i ≤ x i.val := by",
                  "    rw [y_div]",
                  "    exact div_le_self (positive i).le (hone 0 (by decide))",
                  f"  have product_cap : x 0*x 1 ≤ {frac(cap)} := by",
                  f"    have h := small_product_for_pattern_{index} increasing hone facts",
                  "    norm_num <;> linarith only [h]",
                  f"  have scale_upper : (x 0)^2 ≤ {frac(cap)}/y 1 := by",
                  "    apply (le_div_iff₀ (y_positive 1)).2",
                  "    rwa [← first_product]",
                  f"  obtain ⟨coordinate_0, coordinate_1, coordinate_2, coordinate_3, coordinate_4, coordinate_5⟩ :=",
                  f"    coordinate_bounds_for_pattern_{index} increasing hone facts"])
    if interval is not None:
        lines.extend(["  obtain ⟨band_scale_lower, band_scale_upper⟩ :",
                      f"      {frac(interval[0])}/y 1 ≤ (x 0)^2 ∧ (x 0)^2 ≤ {frac(interval[1])}/y 1 :=",
                      "    scale_window_of_first_product (x := xf) ordered positive_0 band_lower band_upper"])
    lines.extend(tie_facts(system["equations"]))
    lines.extend(["  apply refute z (normalizedGaps_pos ordered positive_0)",
                  "  intro i hi", f"  have hi' : i < {len(labels)} := by simpa [rows] using hi",
                  "  interval_cases i"])
    for i, label in enumerate(labels):
        lines.extend([f"  · change 0 ≤ eval z row{i}", f"    rw [normalized_row_{i}]"])
        lines.extend(shape_row_proof(label, by_quartet, cap, interval, caps))
    lines.extend(["", "#print axioms contradict_geometry", "", f"end {namespace}", ""])
    return "\n".join(lines)


def partition_branch(cases, cap):
    if len(cases) == 1 and cases[0][1] is None:
        namespace = cases[0][0]
        return [f"  · exact {namespace}.contradict_geometry {namespace}.impossible increasing hone facts"]
    if not cases or any(interval is None for _, interval in cases):
        raise ValueError("Expected a complete set of interval certificates")
    cases = sorted(cases, key=lambda item: item[1][0])
    if cases[0][1][0] > 1 or cases[-1][1][1] < cap or any(
            not right[1][0] <= left[1][1] < right[1][1] for left, right in zip(cases, cases[1:])):
        raise ValueError(f"Certificate intervals leave a gap before {cap}: {cases}")
    def choose(i, indent, lower):
        namespace, (_, high) = cases[i]
        if i == len(cases) - 1:
            return [f"{indent}have product_cap := small_product_bound_for_residual_cases increasing hone facts",
                    f"{indent}  (by decide)",
                    f"{indent}norm_num [shapeScaleCap] at product_cap",
                    f"{indent}exact {namespace}.contradict_geometry {namespace}.impossible increasing hone facts",
                    f"{indent}  (by linarith only [{lower}]) (by linarith only [product_cap])"]
        rest = choose(i + 1, indent + "  ", f"lt_of_not_ge choice_{i}")
        return [f"{indent}by_cases choice_{i} : x 0*x 1 ≤ {frac(high)}",
                f"{indent}· exact {namespace}.contradict_geometry {namespace}.impossible increasing hone facts",
                f"{indent}    (by linarith only [{lower}]) choice_{i}",
                f"{indent}· {rest[0].lstrip()}", *rest[1:]]
    first = "  · have product_one := six_product_one_le hone (a := 0) (b := 1) (by decide) (by decide)"
    return [first, *choose(0, "    ", "product_one")]


def assemble(modules, grouped, gap_bounds):
    imports = "\n".join(
        f"import {module}\nimport {module.removesuffix('Geometry')}Combined" for module in modules)
    alternatives = " | ".join("rfl" for _ in gap_bounds)
    proofs = [line for index, num, den, _ in gap_bounds for line in partition_branch(grouped[index], Fraction(den, num))]
    return f"""{imports}
import SixPointResidualScaleBounds

namespace RichHyperbola

theorem residual_polynomial_cases_impossible {{x : ℕ → ℝ}}
    (increasing : ∀ {{i j}}, i < j → j < 6 → x i < x j) (hone : ∀ i < 6, 1 ≤ x i)
    {{apices : List Nat}} (facts : follows (· < ·) (codedScore x) (candidateEdges apices))
    (member : apices ∈ scaleBoundedCandidates) : False := by
  simp only [scaleBoundedCandidates, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with {alternatives}
{chr(10).join(proofs)}

#print axioms residual_polynomial_cases_impossible

end RichHyperbola
"""


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--module")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "shape-certificate-lean/manifest.json").read_bytes())
    systems = json.loads((root / "six-point-remaining-systems.json").read_bytes())["systems"]
    by_index = {system["pattern"]: system for system in systems}
    caps = verify_bounds(systems, json.loads((root / "six-point-coordinate-bounds.json").read_bytes()))
    gap_bounds = verify_gap_bounds(root / "SixPointGapBounds.lean", systems)
    patterns = json.loads((root / "six-hyperbola-certificate.json").read_bytes())
    args.directory.mkdir(parents=True, exist_ok=True)
    names = []
    groups = {index: [] for index, *_ in gap_bounds}
    selected = [item for item in manifest if args.module is None or item["module"] == args.module]
    if not selected:
        parser.error(f"Unknown certificate module {args.module}")
    for item in selected:
        index = item["pattern"]
        namespace = item["module"]
        certificate = json.loads((root / item["input"]).read_bytes())
        maximum = Fraction(3) if index in (18, 56) else Fraction(8, 3)
        module = feasibility_module(namespace, certificate, by_index[index], caps[index], maximum,
                                    patterns[index - 1]["ties"])
        names.append(f"{namespace}Geometry")
        interval = certificate.get("product_interval")
        groups[index].append((namespace, None if interval is None else tuple(map(Fraction, interval))))
        (args.directory / f"{names[-1]}.lean").write_text(module, encoding="utf-8", newline="\n")
    (args.directory / "geometry-modules.txt").write_text("\n".join(names) + "\n", encoding="utf-8", newline="\n")
    if args.module is None:
        (args.directory / "SixPointResidualPolynomialCases.lean").write_text(assemble(names, groups, gap_bounds),
                                                                            encoding="utf-8", newline="\n")
    print(f"Generated the geometric obligations for {len(names)} polynomial certificates.")


if __name__ == "__main__":
    main()
