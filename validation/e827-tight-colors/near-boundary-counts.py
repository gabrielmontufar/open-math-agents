from math import comb, isqrt

TOTAL_TRIPLES = comb(37, 3)
TOTAL_FIVES = comb(37, 5)

def audit(deficit):
    pairs = (22644 - deficit) // 2
    energy_cap = 803862 - 18 * deficit
    budget = 5802192 - 458 * deficit
    assert budget < 596 * 154 + 2980
    for p in range(154, budget // 596 + 1):
        bad_fours = pairs - p
        w_min = 8 * bad_fours - 3 * TOTAL_TRIPLES
        clean_base = TOTAL_FIVES - 33 * bad_fours
        overlap_max = (energy_cap - 4 * pairs) // 2 - clean_base
        xi = 5 * overlap_max // 2 - w_min
        partial = (5 * overlap_max - 2 * w_min) // 3
        count_d3 = 4 * bad_fours - 2 * TOTAL_TRIPLES - 2 * xi
        complete = (max(0, count_d3 - 12 * partial) + 19) // 20
        surplus = (energy_cap - 4 * pairs - 2 * (clean_base + (2 * w_min + 4) // 5)) // 2
        m = (1 + isqrt(1 + 8 * (xi // 10))) // 2
        if deficit == 12464:
            assert xi <= 237 and m <= 7
            available = 4 * surplus + 7 * (6 + 1 + 1)
        else:
            available = m * surplus
        assert 5 * complete > available
        print(deficit, p, complete, surplus, m, 5 * complete, available)

if __name__ == "__main__":
    print("D P complete_min surplus_max multiplicity required available")
    for d in (12464, 12466, 12468):
        audit(d)
