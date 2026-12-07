"""Give each sparse weight row its exact geometric justification."""

from argparse import ArgumentParser
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from math import lcm
from pathlib import Path

from six_hyperbola_certificate import PAIRS, choices, diff, minus, nonnegative_solution, triple_diff


def coordinates_of_pair(pair):
    return tuple(sum(gap < vertex for vertex in pair) for gap in range(5))


PAIR_COORDINATES = tuple(map(coordinates_of_pair, PAIRS))


def sign_generators(pattern):
    gaps = [tuple(int(i == j) for i in range(5)) for j in range(5)]
    products = [minus(coordinates_of_pair((b, c)), coordinates_of_pair((a, d)))
                for a, b, c, d, _, _ in pattern]
    return gaps + products


def div_free_signs(generators):
    @cache
    def certify(target):
        if not any(target):
            return {"scale": 1, "coefficients": [0] * len(generators)}
        orientations = tuple(1 if val >= 0 else -1 for val in target)
        columns = [tuple(a * b for a, b in zip(orientations, row, strict=True)) for row in generators]
        solution = nonnegative_solution(columns, [abs(val) for val in target])
        if solution is None:
            return None
        scale = lcm(*(value.denominator for value in solution))
        coefficients = [int(scale * value) for value in solution]
        expected = tuple(scale * val for val in target)
        actual = tuple(sum(c * r for c, r in zip(coefficients, column, strict=True))
                       for column in zip(*generators, strict=True))
        if actual != expected or min(coefficients) < 0 or not any(coefficients):
            raise ValueError(f"Invalid sign certificate for {target}")
        return {"scale": scale, "coefficients": coefficients}

    return certify


def pattern_rows(index, pattern, witness):
    sign = div_free_signs(sign_generators(pattern))
    differences = [[minus(larger, smaller) for larger in PAIR_COORDINATES] for smaller in PAIR_COORDINATES]
    strict_rows = [(tuple(row), multiplier) for row, multiplier in witness["strict"]]
    needed = {row for row, _ in strict_rows}
    reasons = {}
    equalities = {}
    for tie, (a, b, c, d, apex, other) in enumerate(pattern):
        equalities[triple_diff(a, b, c, d, apex)] = {"type": "tie", "tie": tie}
        crossing = triple_diff(a, b, c, d, other)
        row = crossing if other < apex else tuple(-v for v in crossing)
        if row in needed:
            reasons[row] = {"type": "crossing", "tie": tie}

    for lower, pair in enumerate(PAIRS):
        for higher, higher_pair in enumerate(PAIRS):
            row = diff([higher_pair], [pair])
            if row not in needed or row in reasons:
                continue
            order = sign(differences[lower][higher])
            if order and any(order["coefficients"]):
                reasons[row] = {"type": "product_order", "pairs": [lower, higher], "order": order}

    for first, start in enumerate(PAIRS):
        for second, end in enumerate(PAIRS):
            lower = differences[first][second]
            if not any(lower):
                continue
            for third, higher_start in enumerate(PAIRS):
                for fourth, higher_end in enumerate(PAIRS):
                    row = diff([higher_end, start], [higher_start, end])
                    if row not in needed or row in reasons:
                        continue
                    interval_sign = sign(lower)
                    base_sign = sign(differences[first][third])
                    ratio_sign = sign(minus(differences[third][fourth], lower))
                    if not all((interval_sign, base_sign, ratio_sign)):
                        continue
                    if not any(interval_sign["coefficients"]):
                        continue
                    if not (any(base_sign["coefficients"]) or any(ratio_sign["coefficients"])):
                        continue
                    reasons[row] = {"type": "increment", "pairs": [first, second, third, fourth],
                                    "interval": interval_sign, "base": base_sign, "ratio": ratio_sign}
    missing = needed - reasons.keys()
    if missing:
        raise ValueError(f"Missing geometric reasons for pattern {index}: {sorted(missing)}")
    return {
        "pattern": index,
        "ties": pattern,
        "strict": [{"row": row, "multiplier": multiplier, "reason": reasons[row]}
                   for row, multiplier in strict_rows],
        "equal": [{"row": row, "multiplier": multiplier, "reason": equalities[tuple(row)]}
                  for row, multiplier in witness["equal"]],
    }


def main():
    parser = ArgumentParser()
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    source = Path(__file__).with_name("six-hyperbola-certificate.json").read_bytes()
    checked = json.loads(source)
    certified = []
    patterns = list(choices())
    for index, (pattern, record) in enumerate(zip(patterns, checked, strict=True), start=1):
        if pattern != tuple(map(tuple, record["ties"])):
            raise ValueError(f"Tie data differs for pattern {index}")
        if record["witness"] is not None:
            certified.append(pattern_rows(index, pattern, record["witness"]))
    if len(certified) != 41:
        raise ValueError(f"Expected the 41 checked weight cases, found {len(certified)}")
    counts = Counter(row["reason"]["type"] for w in certified for row in w["strict"] + w["equal"])
    payload = {"source_sha256": sha256(source).hexdigest(), "patterns": certified, "row_counts": dict(counts)}
    args.output.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps({"patterns": len(certified), "rows": dict(counts)}, sort_keys=True))


if __name__ == "__main__":
    main()
