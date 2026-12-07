"""Read and verify the integer witnesses used to bound the first product."""

from fractions import Fraction
import re


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verify_gap_bounds(path, systems):
    data = path.read_text(encoding="utf-8").split("def sixPointGapBounds : List GapBound := [", 1)[1]
    data = data.split("\n\ntheorem", 1)[0]
    entries = re.findall(r"⟨(\d+),\s*(\d+),\s*(\d+),\s*\[(.*?)\]⟩", data, re.S)
    lookup = {system["pattern"]: system for system in systems}
    verified = {}
    for identifier, num, den, rows in entries:
        identifier, num, den = int(identifier), int(num), int(den)
        require(identifier in lookup and identifier not in verified and num > 0 and den > 0,
                f"Invalid gap bound header for {identifier}")
        terms = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([\d,]+)⟩", rows)]
        require([term[:5] for term in terms] == [tuple(eq["tie"]) for eq in lookup[identifier]["equations"]],
                f"Gap bounds use different ties for {identifier}")
        require(any(term[-2] > 0 for term in terms), f"Missing positive gap weight for {identifier}")
        for i in range(5):
            coefficient = 0
            for a, b, c, d, _, u, v in terms:
                left = int(a <= i < b)
                right = int(c <= i < d)
                coefficient += den*(u-v)*(left-right) - num*u*left
            require(coefficient >= 0, f"Gap bound fails for {identifier} at gap {i}")
        bound = Fraction(3) if identifier in (18, 56) else Fraction(8, 3)
        require(Fraction(den, num) <= bound, f"Gap bound is too weak for {identifier}")
        verified[identifier] = (num, den, terms)
    require(verified.keys() == lookup.keys(), "Gap bounds do not cover every residual pattern")
    return [(identifier, num, den, terms) for identifier, (num, den, terms) in verified.items()]
