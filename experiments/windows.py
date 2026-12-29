"""Exact checks for the pair-window budget (Erdos41/Windows.lean).

For a B3 set A of positive integers and h >= 1 the theorem states
    sum over a <= b in A of |A cap [a+b, a+b+h)| <= h.
Run with Python 3.10 or later.
"""

from bisect import bisect_left
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb


def is_b3(points):
    sums = [sum(t) for t in combinations_with_replacement(sorted(points), 3)]
    return len(sums) == len(set(sums))


def window_sum(points, h):
    pts = sorted(points)
    return sum(bisect_left(pts, a + b + h) - bisect_left(pts, a + b)
               for i, a in enumerate(pts) for b in pts[i:])


def b3_subsets(n):
    """All B3 subsets of [1, n], by depth-first search on the largest element."""
    out = []

    def extend(chosen, sums, start):
        out.append(tuple(chosen))
        for x in range(start, n + 1):
            new = [3 * x] + [2 * x + a for a in chosen] + [x + 2 * a for a in chosen]
            new += [x + a + b for i, a in enumerate(chosen) for b in chosen[i + 1:]]
            if len(set(new)) == len(new) and not sums.intersection(new):
                extend(chosen + [x], sums | set(new), x + 1)

    extend([], frozenset(), 1)
    return out


def check_exhaustive(n=22):
    sets = b3_subsets(n)
    assert all(is_b3(s) for s in sets)
    worst = Fraction(0)
    tight = 0
    for s in sets:
        cap = comb(len(s) + 1, 2) * len(s)
        for h in range(1, cap + 2):
            v = window_sum(s, h)
            assert v <= h, (s, h, v)
            worst = max(worst, Fraction(v, h))
            tight += v == h
    print(f"B3 subsets of [1,{n}]:", len(sets), "max sum/h:", worst,
          "equality cases:", tight)


def check_witness():
    # Beltran's chain with A(N) >= N^(1/3) for 1 <= N <= 5832.
    w = [1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
         2603, 2955, 4081, 4689]
    assert is_b3(w)
    assert all(sum(x <= N for x in w) ** 3 >= N for N in range(1, 5833))
    worst = max(Fraction(window_sum(w, h), h) for h in range(1, 20000))
    print("Dense witness of length 18, max sum/h:", worst)


def check_control():
    # Not B3: 1+1+4 = 2+2+2.  The budget fails at h = 1.
    s = (1, 2, 4)
    assert not is_b3(s) and window_sum(s, 1) == 2
    print("Control {1,2,4} (not B3) gives sum 2 > h = 1")


def check_constants():
    # (1+k)^(1/3) - 1 >= k/4 on [0,1] follows from 2^(1/3) >= 5/4 and concavity.
    assert Fraction(5, 4) ** 3 <= 2
    # 2^(2/3) <= 8/5 is used to write the harmonic budget with rationals.
    assert 2 * 2 <= Fraction(8, 5) ** 3
    print("Constant checks passed")


if __name__ == "__main__":
    check_exhaustive()
    check_witness()
    check_control()
    check_constants()
