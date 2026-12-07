from fractions import Fraction
from functools import cache, reduce
from itertools import combinations
from pathlib import Path
import json
import math


POINTS = tuple(range(6))
PAIRS = tuple(combinations(POINTS, 2))
TRIPLES = tuple(combinations(POINTS, 3))
FIVES = tuple(combinations(POINTS, 5))
PAIR_IDX = {p: i for i, p in enumerate(PAIRS)}
TRIPLE_IDX = {t: i for i, t in enumerate(TRIPLES)}


def alt(five, apex):
    a, b, c, d = (i for i in five if i != apex)
    other, = (i for i in POINTS if i not in five)
    return a, b, c, d, apex, other


def crossing_edges(choice):
    a, b, c, d, apex, other = choice

    def indices(i):
        return TRIPLE_IDX[tuple(sorted((i, a, d)))], TRIPLE_IDX[tuple(sorted((i, b, c)))]

    extreme, middle = indices(apex)
    hi, lo = indices(other)
    left, right = (lo, hi) if other < apex else (hi, lo)
    return [(extreme, middle, False), (middle, extreme, False), (left, right, True)]


def acyclic(edges):
    size = len(TRIPLES)
    reach = [1 << i for i in range(size)]
    for i, j, _ in edges:
        reach[i] |= 1 << j
    for i in range(size):
        mask = 1 << i
        for j in range(size):
            if reach[j] & mask:
                reach[j] |= reach[i]
    return all(not (reach[j] & (1 << i)) for i, j, st in edges if st)


def choices():
    dominance = [(i, j, True) for i, t in enumerate(TRIPLES)
                 for j, u in enumerate(TRIPLES) if i != j and all(a <= b for a, b in zip(t, u))]

    def visit(k, edges, assumptions):
        if k == len(FIVES):
            yield assumptions
            return
        for apex in FIVES[k]:
            tie = alt(FIVES[k], apex)
            full_edges = edges + crossing_edges(tie)
            if acyclic(full_edges):
                yield from visit(k + 1, full_edges, assumptions + (tie,))

    yield from visit(0, dominance, ())


def diff(positive, negative):
    row = [0] * len(PAIRS)
    for sign, pairs in ((1, positive), (-1, negative)):
        for p in pairs:
            row[PAIR_IDX[tuple(sorted(p))]] += sign
    return tuple(row)


def pair_inequalities():
    for a, b in PAIRS:
        if a + 1 < b:
            yield diff([(a + 1, b)], [(a, b)])
        if b + 1 in POINTS:
            yield diff([(a, b + 1)], [(a, b)])
    for a, b, c, d in combinations(POINTS, 4):
        yield diff([(a, b), (c, d)], [(a, c), (b, d)])
        yield diff([(a, c), (b, d)], [(a, d), (b, c)])


def triple_diff(a, b, c, d, s):
    return diff([(a, d), (a, s), (d, s)], [(b, c), (b, s), (c, s)])


def facts(pattern):
    strict = list(pair_inequalities())
    equal = []
    for a, b, c, d, s, t in pattern:
        equal.append(triple_diff(a, b, c, d, s))
        cross = triple_diff(a, b, c, d, t)
        strict.append(cross if t < s else tuple(-v for v in cross))
        strict.append(diff([(b, c)], [(a, d)]))
    return strict, equal


def nonnegative_solution(columns, rhs):
    """A rational phase I simplex for A x = b, x >= 0, b >= 0."""
    width, height = len(columns), len(rhs)
    tableau = [[Fraction(x) for x in row] + [Fraction(i == j) for j in range(height)]
               + [Fraction(rhs[i])] for i, row in enumerate(zip(*columns))]
    basis = [width + i for i in range(height)]
    costs = [0] * width + [-1] * height
    while True:
        artificial_rows = [i for i, j in enumerate(basis) if j >= width]
        if all(tableau[i][-1] == 0 for i in artificial_rows):
            solution = [Fraction(0)] * width
            for i, j in enumerate(basis):
                if j < width:
                    solution[j] = tableau[i][-1]
            assert all(x >= 0 for x in solution)
            assert all(sum(v * x for v, x in zip(row, solution)) == b
                       for row, b in zip(zip(*columns), rhs))
            return solution
        enter = next((j for j, c in enumerate(costs)
                      if c + sum(tableau[i][j] for i in artificial_rows) > 0), None)
        if enter is None:
            return None
        leave = min((i for i, row in enumerate(tableau) if row[enter] > 0),
                    key=lambda i: (tableau[i][-1] / tableau[i][enter], basis[i]))
        pivot = tableau[leave][enter]
        tableau[leave] = [x / pivot for x in tableau[leave]]
        for i, row in enumerate(tableau):
            if i == leave or row[enter] == 0:
                continue
            tableau[i] = [x - row[enter] * p for x, p in zip(row, tableau[leave])]
        basis[leave] = enter


def make_witness(strict, equal):
    width = len(strict)
    columns = [tuple(row) + (1,) for row in strict]
    columns += [tuple(row) + (0,) for row in equal]
    columns += [tuple(-x for x in row) + (0,) for row in equal]
    sol = nonnegative_solution(columns, [0] * len(PAIRS) + [1])
    if sol is None:
        return None
    multiplier = math.lcm(*(x.denominator for x in sol))
    ints = [int(multiplier * x) for x in sol]
    weights = ints[:width]
    multipliers = [ints[width + i] - ints[width + len(equal) + i] for i in range(len(equal))]
    return weights, multipliers


def verify_witness(strict, equal, weights, multipliers):
    assert len(strict) == len(weights) and len(equal) == len(multipliers)
    assert all(w >= 0 for w in weights) and any(w > 0 for w in weights)
    assert all(x == 0 for x in zip_sum(strict + equal, list(weights) + list(multipliers)))


def zip_sum(rows, weights):
    return [sum(w * c for w, c in zip(weights, col)) for col in zip(*rows)]


def primitive(row):
    row = tuple(row)
    divisor = reduce(math.gcd, row, 0)
    return tuple(x // divisor for x in row) if divisor else row


def strictly_feasible(inequalities):
    """Eliminate variables from a homogeneous system of strict inequalities."""
    rows = set(inequalities)
    while rows:
        if any(not any(row) for row in rows):
            return False
        dim = len(next(iter(rows)))
        _, i = min((sum(row[j] > 0 for row in rows) * sum(row[j] < 0 for row in rows), j)
                   for j in range(dim))
        lower = [row for row in rows if row[i] > 0]
        upper = [row for row in rows if row[i] < 0]
        reduced = {row[:i] + row[i + 1:] for row in rows if not row[i]}
        for lo in lower:
            for up in upper:
                reduced.add(primitive(lo[i] * u - up[i] * l
                                      for j, (l, u) in enumerate(zip(lo, up)) if i != j))
        rows = reduced
    return True


def minus(left, right):
    return tuple(x - y for x, y in zip(left, right))


def convex_inequalities(pattern):
    """Compare h-increments using orders of log pair sums and log intervals."""
    gaps = tuple(range(len(POINTS) - 1))
    bases = {tuple(int(i == j) for i in gaps) for j in gaps}
    sums = {p: tuple(sum(i < endpoint for endpoint in p) for i in gaps) for p in PAIRS}
    sign_constraints = bases | {minus(sums[b, c], sums[a, d]) for a, b, c, d, _, _ in pattern}
    assert strictly_feasible(sign_constraints)

    @cache
    def positive(row):
        row = primitive(row)
        if all(x >= 0 for x in row):
            return any(row)
        if all(x <= 0 for x in row):
            return False
        return not strictly_feasible(sign_constraints | {tuple(-x for x in row)})

    intervals = [(a, b, minus(sums[b], sums[a])) for a in PAIRS for b in PAIRS
                 if positive(minus(sums[b], sums[a]))]
    inequalities = {diff([b], [a]) for a, b, _ in intervals}
    for a, b, ab in intervals:
        for c, d, cd in intervals:
            order = minus(sums[c], sums[a])
            length = minus(cd, ab)
            if (any(order) and not positive(order)) or (any(length) and not positive(length)):
                continue
            if any(order) or any(length):
                inequalities.add(diff([d, a], [c, b]))
    return sorted(inequalities)


if __name__ == "__main__":
    results = []
    basic_hits = 0
    for pattern in choices():
        strict, equal = facts(pattern)
        witness = make_witness(strict, equal)
        basic_hits += witness is not None
        enhanced = witness is None
        if enhanced:
            strict = sorted(set(strict + convex_inequalities(pattern)))
            witness = make_witness(strict, equal)
        if witness is not None:
            verify_witness(strict, equal, *witness)
        sparse = None
        if witness is not None:
            weights, multipliers = witness
            sparse = {
                "strict": [(r, w) for r, w in zip(strict, weights) if w],
                "equal": [(r, m) for r, m in zip(equal, multipliers) if m],
            }
        results.append({"ties": pattern, "enhanced": enhanced, "witness": sparse})
    hits = sum(r["witness"] is not None for r in results)
    print(f"{len(results)} consistent graph patterns; {hits} exact linear contradictions")
    print(f"{basic_hits} basic contradictions; {hits - basic_hits} from additional convexity")
    print(f"{len(results) - hits} survivors")
    target = Path(__file__).with_name("six-hyperbola-certificate.json")
    target.write_text(json.dumps(results, separators=(",", ":")) + "\n", encoding="utf-8")
