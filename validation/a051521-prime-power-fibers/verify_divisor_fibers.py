from array import array
from json import loads
from math import isqrt, prod
from pathlib import Path


def smallest_factors(limit):
    factors = array("I", [0]) * (limit + 1)
    for prime in range(2, isqrt(limit) + 1):
        if factors[prime]:
            continue
        for multiple in range(prime * prime, limit + 1, prime):
            if not factors[multiple]:
                factors[multiple] = prime
    return factors


def factorize(number, smallest):
    factors = {}
    while number > 1:
        prime = smallest[number] or number
        exponent = 0
        while number % prime == 0:
            number //= prime
            exponent += 1
        factors[prime] = exponent
    return factors


def divisor_count(factors):
    return prod(exponent + 1 for exponent in factors.values())


def upper_index(c, factors):
    # The prime-power estimate gives 35 * tau(t)^3 <= 1536 * t.
    # For n = c*d, d = tau(c*d) <= tau(c)*tau(d).
    return isqrt(1536 * min(c, divisor_count(factors) ** 3) // 35)


def exact_indices(c_factors, limit, smallest):
    c_divisors = divisor_count(c_factors)
    confirmed = []
    for index in range(1, limit + 1):
        index_factors = factorize(index, smallest)
        if index > c_divisors * divisor_count(index_factors):
            continue
        for prime, exponent in c_factors.items():
            index_factors[prime] = index_factors.get(prime, 0) + exponent
        if index == divisor_count(index_factors):
            confirmed.append(index)
    return confirmed


def main():
    witness_file = Path(__file__).with_name("a051521-witnesses.json")
    witnesses = loads(witness_file.read_text(encoding="utf-8"))
    parsed = []
    for witness in witnesses:
        c = int(witness["c"])
        factors = dict(witness["factors"])
        assert len(factors) == len(witness["factors"])
        for prime, exponent in factors.items():
            assert prime >= 2 and exponent > 0
            assert all(prime % divisor for divisor in range(2, isqrt(prime) + 1))
        assert prod(prime**exponent for prime, exponent in factors.items()) == c
        parsed.append((witness, c, factors, upper_index(c, factors)))
    smallest = smallest_factors(max(limit for _, _, _, limit in parsed))
    for witness, c, factors, limit in parsed:
        actual = exact_indices(factors, limit, smallest)
        assert actual == witness["indices"]
        assert len(actual) == witness["multiplicity"]
        print(f'{len(actual)} solutions for c={c}; 1 <= d <= {limit}; d={actual}')


if __name__ == "__main__":
    main()
