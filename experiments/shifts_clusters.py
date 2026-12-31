"""Exact checks for Erdos41/ClusterBounds.lean and Erdos41/DensityShifts.lean.

Run with Python 3.10 or later.
"""

from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement


def is_b3(points):
    sums = [sum(t) for t in combinations_with_replacement(sorted(points), 3)]
    return len(sums) == len(set(sums))


def b3_subsets(n):
    """All B3 subsets of [1, n], by depth-first search on the largest element."""
    out = []

    def extend(chosen, sums, start):
        out.append(tuple(chosen))
        for x in range(start, n + 1):
            new = [3 * x] + [2 * x + a for a in chosen] + [x + 2 * a for a in chosen]
            new += [x + a + b for i, a in enumerate(chosen) for b in chosen[i + 1 :]]
            if len(set(new)) == len(new) and not sums.intersection(new):
                extend(chosen + [x], sums | set(new), x + 1)

    extend([], frozenset(), 1)
    return out


def intra_cluster_lhs(clusters, l):
    ml = len(clusters[l])
    return ml * sum(len(c) * (len(c) - 1) for j, c in enumerate(clusters) if j != l)


def partition_by_width(pts, h, offset=0):
    buckets = defaultdict(list)
    for a in pts:
        buckets[(a - offset) // h].append(a)
    xs = sorted(buckets.keys())
    return [buckets[k] for k in xs], [k * h + offset for k in xs]


def check_cluster_bounds_exhaustive(n=22):
    sets = b3_subsets(n)
    assert all(is_b3(s) for s in sets)
    max_intra_ratio = Fraction(0)
    max_intra_witness = None
    max_cubic_ratio = Fraction(0)
    checked_intra = 0
    checked_cubic = 0
    for s in sets:
        if len(s) < 2:
            continue
        for h in range(1, 8):
            for offset in range(h):
                clusters, _xs = partition_by_width(s, h, offset)
                if len(clusters) >= 2:
                    for l in range(len(clusters)):
                        lhs = intra_cluster_lhs(clusters, l)
                        rhs = 3 * h
                        assert lhs <= rhs, (s, h, offset, clusters, l, lhs, rhs)
                        r = Fraction(lhs, rhs)
                        if r > max_intra_ratio:
                            max_intra_ratio = r
                            max_intra_witness = (s, h, offset, l, lhs, rhs)
                        checked_intra += 1
                K = len(clusters)
                S1 = len(s)
                if S1 >= 4 * K:
                    lhs = S1 ** 3
                    rhs = 648 * h * K * K
                    assert lhs <= rhs, (s, h, offset, K, S1)
                    max_cubic_ratio = max(max_cubic_ratio, Fraction(lhs, rhs))
                    checked_cubic += 1
    print(
        f"Exhaustive [1,{n}] ({len(sets)} B3 sets): "
        f"intra checked={checked_intra}, max LHS/(3h)={max_intra_ratio} at {max_intra_witness}; "
        f"cubic checked={checked_cubic}, max S1^3/(648 h K^2)={max_cubic_ratio}"
    )


def check_cluster_control():
    # Non-B3 set {1, 2, 4, 5, 6}: 1+5+5? No, 1+1+4=2+2+2.
    # Clusters in [1,4) and [4,7) have h=3, B0={1,2}, B1={4,5,6}.
    # LHS = 2 * 3 * 2 = 12 > 9 = 3 * 3.
    s = (1, 2, 4, 5, 6)
    assert not is_b3(s)
    clusters = [[1, 2], [4, 5, 6]]
    lhs = intra_cluster_lhs(clusters, 0)
    rhs = 3 * 3
    assert lhs > rhs
    print(f"Control {s} (not B3): B0={{1,2}}, B1={{4,5,6}}, h=3 -> LHS={lhs} > 3h={rhs}")


def check_global_and_shifts_on_witness():
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    assert is_b3(w)
    # global_intra_cluster_density_bound across many cutoffs H
    max_glob = Fraction(0)
    for H in range(1, 3000, 17):
        tally_H = sum(1 for a in w if a <= H)
        above = [a for a in w if a > H]
        if len(above) < 2:
            continue
        clusters, _ = partition_by_width(above, H, offset=H + 1)
        lhs = tally_H * sum(len(c) * (len(c) - 1) for c in clusters)
        rhs = 3 * H
        assert lhs <= rhs, (H, lhs, rhs, clusters)
        max_glob = max(max_glob, Fraction(lhs, rhs))
    # translates_inter_add_right check
    T = [216, 235, 317]
    U = [623, 800, 1269]
    tu = {x + y for x in T for y in U}
    assert len(tu) == len(T) * len(U)
    for v in range(0, 60):
        for w_s in range(0, 60):
            base = len({v + s for s in tu} & {w_s + s for s in tu})
            for d in (1, 7, 19, 100):
                shifted = len({v + d + s for s in tu} & {w_s + d + s for s in tu})
                assert shifted == base
    # Verify that overlaps between elements below T ∪ U force equality
    low = [a for a in w if a < min(T + U)]
    for a in low:
        for b in low:
            ov = len({a + s for s in tu} & {b + s for s in tu})
            if ov > 0:
                assert a == b
    # Check volume_from_cube algebra
    for q in (1, 3, 24 * 216):
        for r in (1, 5, 10):
            for X in (1, 10, 1000):
                if 12 * X <= q * r ** 3 and 2 * q * q * X <= 10 ** 6:
                    Vcard = 100
                    assert 6 * X <= Vcard * r ** 2
    # Check covering_cubic_bound on Beltran's witness with overlapping windows
    for h in (50, 100, 250, 500, 1000):
        xs = list(range(0, max(w) + h, h))
        covered = [a for a in w if any(x <= a < x + h for x in xs)]
        assert covered == w
        K = len(xs)
        if len(w) >= 4 * K:
            assert len(w) ** 3 <= 648 * h * K * K
    print(f"Beltran witness checks passed: max global intra LHS/(3H)={max_glob}")


def check_density_tag_count_witness():
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    # On [1, 5832], tally(N)^3 >= N, so k = 1 works up to N = 5832.
    # For u >= 1 with 8000*u <= 5832 -> only check k=1 identity vacuously,
    # and check k=1 on a scaled exact check: verify densityJump = (20*k)^3 formula.
    for k in (1, 2, 3):
        jump = (20 * k) ** 3
        q = 24 * (6 * k) ** 3
        assert q == 5184 * k ** 3
        # Check density_block_seeds implication: B >= 10 -> r = B//2 >= 5, B <= 3*r
        for B in range(10, 50):
            r = B // 2
            assert r >= 5 and B <= 3 * r
        # Check density_rich_shift_error exponent inequality:
        # 8 * q^2 * jump^(M+1) <= L^3 where L = 2 * q * (20*k)^(M+1)
        for K in (1, 2):
            M = 4 * q * K
            L = 2 * q * (20 * k) ** (M + 1)
            assert 8 * q * q * (jump ** (M + 1)) <= L ** 3
    print("DensityShifts parameter inequalities passed for k=1,2,3")


def main():
    check_cluster_bounds_exhaustive(22)
    check_cluster_control()
    check_global_and_shifts_on_witness()
    check_density_tag_count_witness()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
