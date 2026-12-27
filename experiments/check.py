"""Exact finite checks for Erdős #41. Run with Python 3.10 or later."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import prod


def b3(points):
    sums = [sum(triple) for triple in combinations_with_replacement(points, 3)]
    return len(sums) == len(set(sums))


def costs(weights, mixed):
    result = Counter()
    for x, y in combinations_with_replacement(sorted(weights), 2):
        for z in weights:
            if mixed and z in (x, y):
                continue
            if not mixed and z < y:
                continue
            target = x + y + (-z if mixed else z)
            result[target] += prod(weights[i] for i in {x, y, z})
    return result


def check_indicators():
    for n in range(14):
        count = Counter()
        for mask in product([0, 1], repeat=n):
            points = [i for i, bit in enumerate(mask) if bit]
            weights = dict.fromkeys(points, 1)
            positive = max(costs(weights, False).values(), default=0) <= 1
            mixed = max(costs(weights, True).values(), default=0) <= 1
            assert positive == b3(points) == mixed
            if positive:
                count[len(points)] += 1
    print("B3 subsets of [0,12] by size", dict(sorted(count.items())))


def check_rounding():
    p = Fraction(17, 25)
    weights = dict.fromkeys([1, 2, 3], p)
    maxima = [max(costs(weights, mixed).values()) for mixed in (False, True)]
    assert maxima == [p + p**3, p**2 + p**3]
    assert max(maxima) < 1
    max_size = max(k for k in range(4) if any(b3(s) for s in combinations(weights, k)))
    assert 3*p - max_size == Fraction(1, 25)
    print("Costs at p=17/25", *map(str, maxima), "excess mass", 3*p - max_size)

    # This second vector is the mean of two B3 indicators.
    left, right = {1, 2}, {2, 3}
    assert b3(left) and b3(right)
    mean = {i: Fraction((i in left) + (i in right), 2) for i in left | right}
    assert costs(mean, False)[6] == Fraction(5, 4)
    print("Cost at the midpoint of two B3 vectors", costs(mean, False)[6])


def check_tree():
    # A scaled-down two-level version. Each offset is chosen independently.
    # A fixed set can survive only if all descendants of each prefix
    # prescribe the same offset.
    base, step = 6, 3
    width = base // step
    survival = Counter()
    for root in range(step):
        children = [root + step*i for i in range(width)]
        for offsets in product(range(step), repeat=width):
            leaves = [base*p + off + step*j
                      for p, off in zip(children, offsets) for j in range(width)]
            for k in range(1, len(leaves)+1):
                survival.update(combinations(leaves, k))
    for k in range(1, width**2+1):
        for sample in combinations(range(base**2), k):
            prefixes = {i // base for i in sample}
            possible = len({p % step for p in prefixes}) == 1
            for p in prefixes:
                possible &= len({i % step for i in sample if i // base == p}) == 1
            expected = step**(width - len(prefixes)) if possible else 0
            assert survival[sample] == expected
    print("Distinct nonempty subsets surviving in some toy tree", len(survival))


def check_seeds():
    # Translate the minimum to zero. For each split, fix which seed
    # contains zero so we only visit one order of the two seeds.
    checked = 0
    maximum = 0
    for other in combinations(range(1, 51), 5):
        sample = (0, *other)
        if not b3(sample):
            continue
        for partner in other:
            first = {0, partner}
            for second in combinations(sorted(set(sample) - first), 2):
                points = {x + y for x in first for y in second}
                assert len(points) == 4
                shifts = Counter(x - y for x in points for y in points if x > y)
                u, v = sorted(set(sample) - first - set(second))
                assert shifts[v - u] == 0
                maximum = max(maximum, max(shifts.values()))
                checked += 1
    assert checked > 0 and maximum <= 4
    print("Two-seed splits checked", checked, "maximum overlap", maximum)


def check_parameters():
    # Compare exponents instead of expanding the double exponentials.
    for n in range(1024, 100_001):
        log_seed = 8*n - n//16 - 10
        log_d = 3*(n//16) + 37
        assert 24*(n//4) <= log_seed
        assert 24*n + 2 + 5 <= log_d + 3*log_seed
        assert (24*n + 2).bit_length() + log_d <= log_seed
        cost = 2 + 1024*log_d + 3*(24*n + 2)
        assert cost < 1533*(n//4)
        assert 384*(log_seed + 10) <= 384 + 24*n*127
    print("Shell parameter checks passed for 1024 through 100000")


if __name__ == "__main__":
    check_indicators()
    check_rounding()
    check_tree()
    check_seeds()
    check_parameters()
