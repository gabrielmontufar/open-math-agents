"""Give the Lean kernel explicit intermediate sums for a sparse refutation."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re


ROW = re.compile(r"private def row(\d+) : Poly := \[\n(.*?)\n\]", re.S)
MULTIPLES = re.compile(r"private def multiples : List Multiple := \[\n(.*?)\n\]", re.S)
POWER = r"⟨(\d+(?:, \d+){4})⟩"
TERM = re.compile(rf"⟨{POWER}, (-?\d+)⟩")
MULTIPLE = re.compile(rf"⟨(\d+), {POWER}, (\d+)⟩")


def fields(pattern, source):
    for line in source.splitlines():
        match = pattern.fullmatch(line.strip().removesuffix(","))
        if match is None:
            raise ValueError(f"Unrecognized Lean data: {line}")
        yield match.groups()


def exponents(encoded):
    return tuple(map(int, encoded.split(", ")))


def power_key(power):
    if any(n >= 16 for n in power):
        raise ValueError(f"Exponent exceeds the radix of the Lean normalizer: {power}")
    return sum(n << (4 * i) for i, n in enumerate(power))


def as_power(power):
    return f"⟨{', '.join(map(str, power))}⟩"


def chunks(rows, multiples, limit):
    members = []
    products = 0
    for multiple in multiples:
        row, _, _ = multiple
        size = len(rows[row])
        if members and products + size > limit:
            yield members
            members = []
            products = 0
        members.append(multiple)
        products += size
    if members:
        yield members


def list_definition(name, typ, terms):
    body = ",\n".join(f"  {term}" for term in terms)
    return f"set_option maxRecDepth 40000 in\nprivate def {name} : {typ} := [\n{body}\n]"


def export(source, limit, expected_products, module_directory=None):
    rows = {
        int(number): [(exponents(power), int(coefficient)) for power, coefficient in fields(TERM, body)]
        for number, body in ROW.findall(source)
    }
    match, = MULTIPLES.finditer(source)
    multiples = [(int(row), exponents(power), int(weight)) for row, power, weight in fields(MULTIPLE, match[1])]
    if sum(len(rows[row]) for row, _, _ in multiples) != expected_products:
        raise ValueError("The expansion does not have the audited number of products")
    namespace, = re.findall(r"^namespace (ShapeCase\d+)$", source, re.M)
    first = source[:match.start()].removesuffix("set_option maxRecDepth 40000 in\n").rstrip()
    empty = "private def accumulator0 : Poly := []"
    pieces = [first, empty]
    if module_directory is not None:
        module_directory.mkdir(parents=True, exist_ok=True)
        shared = first.replace("private def row", "def row")
        (module_directory / f"{namespace}Rows.lean").write_text(
            f"{shared}\n\n{empty.removeprefix('private ')}\n\nend {namespace}\n", encoding="utf-8", newline="\n"
        )
    running = defaultdict(int)
    steps = []
    for number, block in enumerate(chunks(rows, multiples, limit), start=1):
        delta = defaultdict(int)
        for row, shift, weight in block:
            for power, coefficient in rows[row]:
                out = tuple(a + b for a, b in zip(shift, power, strict=True))
                delta[out] += weight * coefficient
        fuel = len(running) + len(delta)
        for power, coefficient in delta.items():
            running[power] += coefficient
        chunk_def = list_definition(f"chunk{number}", "List Multiple", (
            f"⟨{row}, {as_power(power)}, {weight}⟩" for row, power, weight in block
        ))
        sum_def = list_definition(f"accumulator{number}", "Poly", (
            f"⟨{as_power(power)}, {running[power]}⟩"
            for power in sorted(running, key=power_key, reverse=True)
        ))
        checks = f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 24000000 in
private theorem transition{number} :
    mergeTerms {fuel} accumulator{number - 1} (normalize (combine rows chunk{number})) =
      accumulator{number} := by rfl

private theorem nonneg_weights{number} : (chunk{number}.all fun m => decide (0 ≤ m.weight)) = true := by
  decide +kernel"""
        pieces.extend((chunk_def, sum_def, checks))
        if module_directory is not None:
            sum_name = f"{namespace}Sum{number:02d}"
            previous_import = f"import {namespace}Sum{number - 1:02d}\n" if number > 1 else ""
            sum_declarations = f"{chunk_def}\n\n{sum_def}".replace("private def", "def")
            (module_directory / f"{sum_name}.lean").write_text(
                f"import SparseRefutation\n\nopen Erdos827Shape\n\nnamespace {namespace}\n\n"
                f"{sum_declarations}\n\nend {namespace}\n",
                encoding="utf-8", newline="\n"
            )
            (module_directory / f"{namespace}Step{number:02d}.lean").write_text(
                f"import {namespace}Rows\n{previous_import}import {sum_name}\n\nopen Erdos827Shape\n\n"
                f"namespace {namespace}\n\n{checks.replace('private theorem', 'theorem')}\n\nend {namespace}\n",
                encoding="utf-8", newline="\n"
            )
        steps.append(f"""  have accumulated{number} := nonneg_after_chunk rows chunk{number} accumulator{number - 1}
    accumulator{number} {fuel} transition{number} nonneg_weights{number} z positive inequalities accumulated{number - 1}""")
    if not steps or any(value > 0 for value in running.values()) or not any(value < 0 for value in running.values()):
        raise ValueError("The final coefficients do not refute the rows")
    final = f"""set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem negative_coefficients :
    (accumulator{len(steps)}.all (fun t => decide (t.coeff ≤ 0)) &&
      accumulator{len(steps)}.any (fun t => decide (t.coeff < 0))) = true := by
  decide +kernel

theorem impossible (z : Fin 5 → ℝ) (positive : ∀ i, 0 < z i)
    (inequalities : ∀ i (hi : i < rows.size), 0 ≤ eval z rows[i]) : False := by
  have accumulated0 : 0 ≤ eval z accumulator0 := by simp [accumulator0]
{chr(10).join(steps)}
  exact refute_of_nonneg _ z positive negative_coefficients accumulated{len(steps)}

#print axioms impossible

end {namespace}"""
    pieces.append(final)
    if module_directory is not None:
        imports = "\n".join(f"import {namespace}Step{i:02d}" for i in range(1, len(steps) + 1))
        (module_directory / f"{namespace}Combined.lean").write_text(
            f"{imports}\n\nopen Erdos827Shape\n\nnamespace {namespace}\n\n{final}\n",
            encoding="utf-8", newline="\n"
        )
    return "\n\n".join(pieces) + "\n", len(steps), len(running)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("source", type=Path)
    parser.add_argument("destination", type=Path)
    parser.add_argument("--chunk-products", type=int, default=1600)
    parser.add_argument("--modules", type=Path)
    args = parser.parse_args()
    if args.chunk_products < 1:
        parser.error("--chunk-products must be positive")
    manifest = json.loads(args.source.with_name("manifest.json").read_bytes())
    case, = [row for row in manifest if row["module"] == args.source.stem]
    raw = args.source.read_bytes()
    if sha256(raw).hexdigest() != case["lean_sha256"]:
        raise ValueError("The Lean input differs from its certificate manifest")
    lean, count, terms = export(raw.decode("utf-8"), args.chunk_products, case["products"], args.modules)
    args.destination.parent.mkdir(parents=True, exist_ok=True)
    args.destination.write_text(lean, encoding="utf-8", newline="\n")
    print(f"{case['module']}: {case['products']} products, {count} transitions, {terms} final terms")
    print(f"sha256 {sha256(lean.encode('utf-8')).hexdigest()}")


if __name__ == "__main__":
    main()
