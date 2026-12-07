"""Identify the sparse certificate rows with polynomials in the normalized gaps."""

from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import re

from export_refutation_chunks import ROW, TERM, exponents, fields
from six_point_coordinate_bounds import verify_bounds


ZERO_POWER = (0,) * 5
PRODUCT_ROW = re.compile(r"([0-5]{4}) product (order|ratio|difference)")
CUBIC_ROW = re.compile(r"([0-5]{4}) apex ([0-5]) (scale 1|scale upper|interval lower|interval upper)")


@dataclass(frozen=True)
class Polynomial:
    lean: str
    coefficients: dict

    def __add__(self, other):
        total = defaultdict(int, self.coefficients)
        for power, value in other.coefficients.items():
            total[power] += value
        return Polynomial(f"({self.lean} + {other.lean})", clean(total))

    def __neg__(self):
        return Polynomial(f"(-{self.lean})", {power: -value for power, value in self.coefficients.items()})

    def __sub__(self, other):
        difference = self + (-other)
        return Polynomial(f"({self.lean} - {other.lean})", difference.coefficients)

    def __mul__(self, other):
        total = defaultdict(int)
        for left, first in self.coefficients.items():
            for right, second in other.coefficients.items():
                exponent = tuple(a + b for a, b in zip(left, right, strict=True))
                total[exponent] += first * second
        return Polynomial(f"({self.lean} * {other.lean})", clean(total))

    def __pow__(self, exponent):
        product = constant(1)
        for _ in range(exponent):
            product *= self
        return Polynomial(f"({self.lean}^{exponent})", product.coefficients)


def clean(terms):
    return {power: value for power, value in terms.items() if value}


def constant(value):
    terms = {ZERO_POWER: value} if value else {}
    return Polynomial(f"({value} : ℝ)", terms)


def coordinate(index):
    terms = {ZERO_POWER: 1}
    for gap in range(index):
        terms[tuple(int(i == gap) for i in range(5))] = 1
    return Polynomial(f"(coordinatesFromGaps z {index})", terms)


def cubic_terms(a, b, c, d, s):
    p = a*b*c*d*s
    return (b*c-a*d, s*((a+d)*(b*c)-(b+c)*(a*d)), p*(a+d-b-c), p*s*(a*d-b*c))


def cap_row(cap, x):
    return constant(cap.numerator) - constant(cap.denominator)*x


def row_formula(label, ceiling, coordinates, interval):
    if label == "shape bound":
        return cap_row(ceiling, coordinate(1))
    if label == "interval shape bound":
        return cap_row(interval[1], coordinate(1))
    coordinate_match = re.fullmatch(r"coordinate ([0-5]) bound", label)
    if coordinate_match:
        i = int(coordinate_match[1])
        return cap_row(coordinates[i], coordinate(i))
    product = PRODUCT_ROW.fullmatch(label)
    if product:
        a, b, c, d = map(coordinate, map(int, product[1]))
        if product[2] == "order":
            return b*c-a*d
        if product[2] == "ratio":
            return a*b*d-b*b*c+(b*d-a*d)
        raise ValueError(f"The product difference needs its tied apex: {label}")
    match = CUBIC_ROW.fullmatch(label)
    if not match:
        raise ValueError(f"Unrecognized polynomial row {label}")
    a, b, c, d = map(coordinate, map(int, match[1]))
    s = coordinate(int(match[2]))
    terms = cubic_terms(a, b, c, d, s)
    arguments = " ".join(value.lean for value in (a, b, c, d, s))
    kind = match[3]
    if kind == "scale 1":
        expanded = terms[0] + terms[1] + terms[2] + terms[3]
        return Polynomial(f"clearedShapeCubic {arguments} 1", expanded.coefficients)
    bound = ceiling if kind == "scale upper" else interval[int(kind == "interval upper")]
    n = constant(bound.numerator)
    v = constant(bound.denominator)*coordinate(1)
    result = terms[0]*v**3 + terms[1]*n*v**2 + terms[2]*n**2*v + terms[3]*n**3
    numerator = Polynomial(f"(shapeCubicNumerator {arguments} {n.lean} {v.lean})", result.coefficients)
    return numerator if kind == "interval lower" else -numerator


def formulas(source, record, system, coordinates):
    labels = list(dict.fromkeys(label for label, _, _ in record["terms"]))
    inputs = [(int(i), body) for i, body in ROW.findall(source)]
    if len(inputs) != len(labels):
        raise ValueError("The Lean rows do not match the number of audited labels")
    ceiling = Fraction(3) if record["pattern"] in (18, 56) else Fraction(8, 3)
    interval = record.get("product_interval")
    if interval is not None:
        interval = tuple(map(Fraction, interval))
    by_quartet = {"".join(map(str, eq["tie"][:4])): eq["tie"][4] for eq in system["equations"]}
    result = []
    for i, (label, (actual_index, body)) in enumerate(zip(labels, inputs, strict=True)):
        if actual_index != i:
            raise ValueError(f"The rows are out of order at row {i}")
        match = PRODUCT_ROW.fullmatch(label)
        if match and match[2] == "difference":
            a, b, c, d = map(coordinate, map(int, match[1]))
            s = coordinate(by_quartet[match[1]])
            expression = a*b*(d-c)+(b-a)-a*b*s*(b*c-a*d)
        else:
            expression = row_formula(label, ceiling, coordinates, interval)
        recorded = {exponents(power): int(coefficient) for power, coefficient in fields(TERM, body)}
        if recorded != expression.coefficients:
            raise ValueError(f"Normalized gap polynomial differs in pattern {record['pattern']} row {i} ({label})")
        result.append((i, label, expression.lean, len(recorded)))
    return result


def row_groups(rows):
    group = []
    terms = 0
    for row in rows:
        if group and (len(group) == 6 or terms + row[3] > 900):
            yield group
            group = []
            terms = 0
        group.append(row)
        terms += row[3]
    if group:
        yield group


def lean_module(namespace, rows):
    result = [f"import {namespace}Rows", "import SixPointShapeRowSigns", "import Mathlib.Tactic.Ring",
              "", "open Erdos827Shape", "", f"namespace {namespace}", ""]
    for i, label, expression, _ in rows:
        result.extend([f"-- {label}", "set_option maxRecDepth 80000 in", "set_option maxHeartbeats 8000000 in",
                       f"theorem normalized_row_{i} (z : Fin 5 → ℝ) :",
                       f"    eval z row{i} = {expression} := by",
                       f"  simp only [row{i}, eval_cons, eval_nil, Term.value, Power.value]",
                       "  norm_num [coordinatesFromGaps, clearedShapeCubic, cubicAt, shapeCubicNumerator] <;> ring", ""])
    result.extend([f"end {namespace}", ""])
    return "\n".join(result)


def main():
    parser = ArgumentParser()
    parser.add_argument("directory", type=Path)
    parser.add_argument("--module")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    raw_dir = root / "shape-certificate-lean"
    manifest = json.loads((raw_dir / "manifest.json").read_bytes())
    systems = json.loads((root / "six-point-remaining-systems.json").read_bytes())["systems"]
    by_index = {system["pattern"]: system for system in systems}
    coordinate_data = json.loads((root / "six-point-coordinate-bounds.json").read_bytes())
    bounds = verify_bounds(systems, coordinate_data)
    selected = [item for item in manifest if args.module is None or item["module"] == args.module]
    if not selected:
        parser.error(f"Unknown certificate module {args.module}")
    args.directory.mkdir(parents=True, exist_ok=True)
    count = 0
    for item in selected:
        namespace = item["module"]
        raw = (raw_dir / f"{namespace}.lean").read_bytes()
        certificate = (root / item["input"]).read_bytes()
        if sha256(raw).hexdigest() != item["lean_sha256"] or sha256(certificate).hexdigest() != item["input_sha256"]:
            raise ValueError(f"The data for {namespace} differs from its manifest")
        rows = formulas(raw.decode("utf-8"), json.loads(certificate), by_index[item["pattern"]], bounds[item["pattern"]])
        count += len(rows)
        parts = []
        for number, group in enumerate(row_groups(rows), start=1):
            module = f"{namespace}RowIdentitiesPart{number:02d}"
            parts.append(f"import {module}")
            (args.directory / f"{module}.lean").write_text(lean_module(namespace, group),
                                                           encoding="utf-8", newline="\n")
        (args.directory / f"{namespace}RowIdentities.lean").write_text("\n".join(parts) + "\n",
                                                                     encoding="utf-8", newline="\n")
    print(f"Matched {count} normalized row formulas across {len(selected)} audited certificates.")


if __name__ == "__main__":
    main()
