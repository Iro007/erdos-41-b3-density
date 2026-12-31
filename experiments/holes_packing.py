"""Exact checks for Erdos41/ClusterHoles.lean and Erdos41/BanachPacking.lean.

Run with Python 3.10 or later.
"""

from collections import defaultdict
from fractions import Fraction


def is_b3(points):
    pts = sorted(points)
    seen = set()
    n = len(pts)
    for i in range(n):
        a = pts[i]
        for j in range(i, n):
            ab = a + pts[j]
            for k in range(j, n):
                s = ab + pts[k]
                if s in seen:
                    return False
                seen.add(s)
    return True


def d4_set(L):
    sums = {a + b for a in L for b in L}
    return {s1 - s2 for s1 in sums for s2 in sums if s1 >= s2}


def cell_counts(S, n, k):
    w = 2 ** (n - k)
    base = 2 ** n
    cnt = [0] * (2 ** k)
    for x in S:
        assert base <= x < 2 * base
        cnt[(x - base) // w] += 1
    return cnt


def cell_energy(S, n, k):
    cnt = cell_counts(S, n, k)
    m = len(S)
    return Fraction(2 ** k, m * m) * sum(c * c for c in cnt)


def grid_val(S, n, k, l, j):
    if 0 <= j < 2 ** l:
        cnt = cell_counts(S, n, k)
        return Fraction(2 ** k, len(S)) * cnt[j // (2 ** (l - k))]
    return Fraction(0)


def check_d4_holes():
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    assert is_b3(w)
    # disjoint_diff_not_inD4 across every split cutoff n
    for n in [10, 50, 200, 500, 1000, 2000, 3000]:
        L = [a for a in w if a <= n - 1]
        H = [a for a in w if a >= n]
        D = d4_set(L)
        for i, x in enumerate(H):
            for y in H[i + 1 :]:
                assert (y - x) not in D, (n, x, y)
    # Non-B3 control for disjoint_diff_not_inD4: {1, 2, 4, 5, 6} -> L={1,2,4}, H={5,6},
    # 6 - 5 = 1 = 4 + 1 - 2 - 2 in D4(L)!
    bad = [1, 2, 4, 5, 6]
    assert not is_b3(bad)
    assert 1 in d4_set([1, 2, 4])
    # Exact check of d4_positive_density_at_scale density on Beltran witness prefix
    for H in [100, 300, 1000, 3000, 4689]:
        L = [a for a in w if a <= H]
        D = {d for d in d4_set(L) if 1 <= d < H}
        print(f"Beltran D4(A ∩ [1,{H}]) in [1,{H}): {len(D)}/{H-1} ({len(D)/(H-1):.3f})")
    print("ClusterHoles exact checks passed (with non-B3 control {1,2,4,5,6})")


def check_banach_packing_identities():
    # Concrete shell S at n = 10 ([1024, 2048)) extracted from a B3 set
    S = [1024, 1100, 1250, 1411, 1597, 1789, 1953]
    # Make sure S is B3 (adjust greedily if needed)
    if not is_b3(S):
        chosen = []
        sums = set()
        for x in [1024, 1100, 1250, 1411, 1597, 1789, 1953, 1307, 1663, 1877]:
            new = {3 * x}
            ok = 3 * x not in sums
            for a in chosen:
                new.update((2 * x + a, x + 2 * a))
            for i, a in enumerate(chosen):
                for b in chosen[i + 1 :]:
                    new.add(x + a + b)
            if ok and len(new) == 1 + 2 * len(chosen) + len(chosen) * (len(chosen) - 1) // 2 and not (sums & new):
                chosen.append(x)
                sums |= new
        S = chosen
    assert is_b3(S)
    n = 10
    assert cell_energy(S, n, 0) == 1
    energies = [cell_energy(S, n, k) for k in range(0, 7)]
    for k in range(6):
        assert energies[k] <= energies[k + 1]
    # Exact Pythagorean identity: avg (f_l - f_k)^2 = E_l - E_k
    for k in range(0, 5):
        for l in range(k, 7):
            avg_sq = Fraction(1, 2 ** l) * sum(
                (grid_val(S, n, l, l, j) - grid_val(S, n, k, l, j)) ** 2
                for j in range(2 ** l)
            )
            assert avg_sq == energies[l] - energies[k]
    # Exact check of shift_overlap_fifth whenever E_l <= (17/16) E_u and 4q <= 2^(l-u)
    checked_ov = 0
    min_ratio = None
    for u in range(0, 5):
        for l in range(u, 7):
            if energies[l] <= Fraction(17, 16) * energies[u]:
                for q in range(0, 2 ** (l - u) // 4 + 1):
                    lhs = Fraction(1, 5) * energies[u]
                    rhs = Fraction(1, 2 ** l) * sum(
                        grid_val(S, n, l, l, j) * grid_val(S, n, l, l, j + q)
                        for j in range(2 ** l)
                    )
                    assert lhs <= rhs, (u, l, q, lhs, rhs)
                    r = rhs / energies[u]
                    min_ratio = r if min_ratio is None else min(min_ratio, r)
                    checked_ov += 1
    # Check global fixed-(n-l) injection on Beltran's witness across multiple dyadic shells
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    by_m = defaultdict(dict)
    total_triples = 0
    for a in w:
        for b in w:
            if not (a < b):
                continue
            n_b = b.bit_length() - 1
            if a >= 2 ** n_b:
                continue
            for c in w:
                if not (b < c < 2 * 2 ** n_b):
                    continue
                for l in range(1, n_b + 1):
                    m = n_b - l
                    h = 2 ** m
                    if b + a < c + 2 * h < b + a + 4 * h:
                        val = c + 2 * h - (b + a)
                        assert 0 < val < 4 * h
                        key = (n_b, l, a, b, c)
                        if val in by_m[m]:
                            assert by_m[m][val] == key, (m, val, by_m[m][val], key)
                        else:
                            by_m[m][val] = key
                            total_triples += 1
    # Check Bernouli bound for J = 32*b*g + 1
    for b in (1, 2, 3):
        for g in (1, 2, 3):
            J = 32 * b * g + 1
            assert Fraction(2 * b * g) < Fraction(17, 16) ** J
    print(
        f"BanachPacking exact checks passed: energies={[float(e) for e in energies[:5]]}, "
        f"overlap checked={checked_ov}, min ov/Eu={float(min_ratio) if min_ratio is not None else None:.3f}, "
        f"global injection triples={total_triples} (0 collisions)"
    )


def main():
    check_d4_holes()
    check_banach_packing_identities()
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
