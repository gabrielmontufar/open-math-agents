from collections import Counter
from itertools import combinations, permutations

VERTICES = range(5)
EDGES = list(combinations(VERTICES, 2))
EDGE_BITS = {edge: 1 << n for n, edge in enumerate(EDGES)}

def bit(i, j):
    return EDGE_BITS[tuple(sorted((i, j)))]

def cycle_masks(length):
    for points in combinations(VERTICES, length):
        for tail in permutations(points[1:]):
            if tail[0] < tail[-1]:
                cycle = (points[0], *tail)
                yield sum(bit(cycle[i], cycle[(i + 1) % length]) for i in range(length)), set(cycle)

def model():
    banned = [mask for size in (3, 5) for mask, _ in cycle_masks(size)]
    four = list(cycle_masks(4))
    data = {}
    for mask in range(1, 1 << len(EDGES)):
        if any(mask & cycle == cycle for cycle in banned):
            continue
        degrees = [0] * 5
        for i, j in EDGES:
            if mask & bit(i, j):
                degrees[i] += 1
                degrees[j] += 1
        if 3 in degrees:
            continue
        middle = tuple((i, j) for i, j in EDGES if mask & bit(i, j) and
                       degrees[i] > 1 and degrees[j] > 1)
        paths = sum((degrees[i] - 1) * (degrees[j] - 1) for i, j in middle)
        cycles = [vertices for cycle, vertices in four if mask & cycle == cycle]
        data[mask] = degrees, middle, paths, cycles
    return data

def partitions(n):
    if n == 0:
        yield ()
        return
    for blocks in partitions(n - 1):
        edge = 1 << (n - 1)
        for i, block in enumerate(blocks):
            yield (*blocks[:i], block | edge, *blocks[i + 1:])
        yield (*blocks, edge)

def audit():
    data = model()
    counts = Counter()
    examples = {}
    for blocks in partitions(len(EDGES)):
        if any(b not in data for b in blocks):
            continue
        local = [data[b] for b in blocks]
        degree_rows = list(zip(*(entry[0] for entry in local)))
        profiles = [sorted((v for v in row if v), reverse=True) for row in degree_rows]
        bad = {i for i, row in enumerate(profiles) if row[0] >= 2}
        parallelograms = sum(row == [2, 2] for row in profiles)
        if parallelograms > 1:
            continue
        cycles = [cycle for entry in local for cycle in entry[3]]
        if any(profiles[next(iter(set(VERTICES) - cycle))] != [2, 2] for cycle in cycles):
            continue
        paths = sum(entry[2] for entry in local)
        assert paths <= max(0, len(bad) - 1)
        middle_degrees = [0] * 5
        for entry in local:
            for i, j in entry[1]:
                middle_degrees[i] += 1
                middle_degrees[j] += 1
        if len(bad) >= 4 and paths >= 3:
            key = (len(bad), paths, len(cycles),
                   tuple(sorted(middle_degrees, reverse=True)), parallelograms)
            counts[key] += 1
            examples.setdefault(key, (blocks, profiles))
    assert {key for key in counts if key[:2] == (5, 4)} == {
        (5, 4, 0, (2, 2, 2, 1, 1), 1),
        (5, 4, 0, (4, 1, 1, 1, 1), 1),
        (5, 4, 1, (2, 2, 2, 2, 0), 1),
    }
    for key, count in sorted(counts.items()):
        blocks, profiles = examples[key]
        colors = [[(i,j) for i,j in EDGES if b & bit(i,j)] for b in blocks]
        print(key, count, colors, profiles)

if __name__ == "__main__":
    audit()
