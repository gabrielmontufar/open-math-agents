"""Produce and check rational upper bounds on every square in a tie pattern."""

from argparse import ArgumentParser
from fractions import Fraction
from math import ceil, exp, lcm, log
from pathlib import Path
import json


def gap_columns(system):
    columns = [[2, 1, 0, 0, 0, 0]]
    for equation in system['equations']:
        a, b, c, d, _ = equation['tie']
        columns.append([int(a < j <= b) - int(c < j <= d) for j in range(6)])
    return columns + [[-n for n in column] for column in columns[1:]]


def log_limits(system, known):
    base = Fraction(3) if system['pattern'] in (18, 56) else Fraction(8, 3)
    limits = [base]
    for equation in system['equations']:
        bound = known[equation['tie'][1]]
        limits.append(Fraction(2) if bound is None else 2 - 1/bound)
    return limits


def validate_step(system, known, target, bound, multipliers):
    columns = gap_columns(system)
    if target not in range(6) or bound <= 0 or len(multipliers) != len(columns):
        raise ValueError('Malformed coordinate certificate')
    if any(c < 0 for c in multipliers) or not any(multipliers[:7]):
        raise ValueError('Invalid coordinate multiplier signs')
    for j, row in enumerate(zip(*columns)):
        if sum(a*b for a, b in zip(row, multipliers)) < int(j <= target):
            raise ValueError(f'Coefficientwise bound fails at gap {j}')
    exponent = lcm(*(c.denominator for c in multipliers))
    rhs = Fraction(1)
    for q, c in zip(log_limits(system, known), multipliers):
        rhs *= q**int(c*exponent)
    if bound**exponent < rhs:
        raise ValueError('Rational product bound fails')
    if known[target] is not None and bound >= known[target]:
        raise ValueError('A coordinate update must tighten the upper bound')


def verify_bounds(systems, records):
    result = {}
    systems_by_pattern = {system['pattern']: system for system in systems}
    for record in records:
        pattern = record['pattern']
        system = systems_by_pattern[pattern]
        known = [None]*6
        for target, text, weights in record['steps']:
            bound = Fraction(text)
            validate_step(system, known, target, bound, [Fraction(c) for c in weights])
            known[target] = bound
        if any(bound is None for bound in known) or known != list(map(Fraction, record['bounds'])):
            raise ValueError(f'Coordinate bounds do not match for pattern {pattern}')
        if pattern in result:
            raise ValueError(f'Duplicate pattern {pattern}')
        result[pattern] = known
    if result.keys() != systems_by_pattern.keys():
        raise ValueError('Coordinate certificates do not cover the source patterns')
    return result


def find_bounds(system):
    import numpy as np
    from scipy.optimize import linprog

    matrix = np.asarray(gap_columns(system)).T
    known = [None]*6
    steps = []
    for _ in range(5):
        for target in range(6):
            limits = log_limits(system, known)
            required = np.asarray([int(j <= target) for j in range(6)])
            optimum = linprog([log(float(q)) for q in limits] + [0]*6,
                              A_ub=-matrix, b_ub=-required, bounds=(0, None), method='highs')
            if not optimum.success:
                raise ValueError(f'No bound found for pattern {system["pattern"]}, coordinate {target}')
            multipliers = [Fraction(float(c)).limit_denominator(10000) for c in optimum.x]
            exponent = lcm(*(c.denominator for c in multipliers))
            product = Fraction(1)
            for q, c in zip(limits, multipliers):
                product *= q**int(c*exponent)
            if exponent == 1:
                bound = product
            else:
                denominator = 8
                numerator = ceil(denominator * exp(optimum.fun))
                bound = Fraction(numerator, denominator)
                while bound**exponent < product:
                    numerator += 1
                    bound = Fraction(numerator, denominator)
            # Preserve small rational inputs in subsequent products.
            if bound.denominator > 8:
                bound = Fraction(ceil(8*bound), 8)
            if known[target] is None or bound < known[target]:
                validate_step(system, known, target, bound, multipliers)
                known[target] = bound
                steps.append((target, str(bound), [str(c) for c in multipliers]))
    return {'pattern': system['pattern'], 'bounds': [str(q) for q in known], 'steps': steps}


def main():
    parser = ArgumentParser()
    parser.add_argument('--verify', action='store_true')
    options = parser.parse_args()
    root = Path(__file__).resolve().parent
    source = json.loads((root / 'six-point-remaining-systems.json').read_bytes())['systems']
    path = root / 'six-point-coordinate-bounds.json'
    if options.verify or path.exists():
        records = json.loads(path.read_bytes())
    else:
        records = [find_bounds(system) for system in source]
    bounds = verify_bounds(source, records)
    if not path.exists():
        path.write_text(json.dumps(records, separators=(',', ':')) + '\n', encoding='utf-8')
    for identifier, values in bounds.items():
        print(identifier, ' '.join(map(str, values)))
    print('Uniform strict upper bound:', max(values[-1] for values in bounds.values()))


if __name__ == '__main__':
    main()
