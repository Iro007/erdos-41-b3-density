"""Computational research probes for Erdos Problem #41.

Probe A: Holes and multiplicity distribution of D4(S) = (S+S)-(S+S) for
         Bose-Chowla B3 sets, greedy B3 sets, and split blocks.
Probe B: Tightness of ClusterBounds (intra-cluster budget and cluster-cubic
         covering bound) and neighborhood clustering at scale d ~ N^(2/3).
Probe C: Multi-scale greedy B3 chains (Beltran-style) tracking running
         min A(N)/N^(1/3), gap distributions, and pair-window budgets.
Probe D: Cross-block Fourier sixth-moment defects and shift energy vs D4 holes.
"""

from bisect import bisect_left
from collections import Counter, defaultdict
import cmath
import math
import random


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


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


def poly_mul_mod(a, b, mod_poly, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % p
    deg_m = len(mod_poly) - 1
    while len(res) - 1 >= deg_m:
        c = res.pop()
        if c:
            shift = len(res) - deg_m
            for i in range(deg_m):
                res[shift + i] = (res[shift + i] - c * mod_poly[i]) % p
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    return tuple(res)


def poly_pow_mod(base, exp, mod_poly, p):
    res = (1,)
    b = base
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, b, mod_poly, p)
        b = poly_mul_mod(b, b, mod_poly, p)
        e >>= 1
    return res


def find_primitive_cubic(p):
    # Find monic irreducible cubic x^3 + c2*x^2 + c1*x + c0 over F_p
    # such that x is a primitive element of F_{p^3}^*.
    order = p ** 3 - 1
    prime_factors = []
    tmp = order
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            prime_factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        prime_factors.append(tmp)
    for c0 in range(1, p):
        for c1 in range(p):
            for c2 in range(p):
                mod_poly = (c0, c1, c2, 1)
                # Irreducible iff no root in F_p
                has_root = False
                for x in range(p):
                    if (c0 + c1 * x + c2 * x * x + x * x * x) % p == 0:
                        has_root = True
                        break
                if has_root:
                    continue
                # Check if x is primitive
                x_poly = (0, 1)
                if poly_pow_mod(x_poly, order, mod_poly, p) != (1,):
                    continue
                if all(poly_pow_mod(x_poly, order // pf, mod_poly, p) != (1,) for pf in prime_factors):
                    return mod_poly
    raise RuntimeError(f"No primitive cubic found for p={p}")


def bose_chowla_b3(p):
    """Bose-Chowla B3 set of size p+1 in [0, p^3 - 2] (mod p^3 - 1)."""
    # Actually Bose-Chowla B_h over F_q^h: {k in [0, q^h - 2] : g^k - theta in F_q} has size q,
    # and we can also include 0 if shifted, or specifically g^k = theta + a for a in F_q gives q elements.
    # For g = x (primitive root of x^3 + c2 x^2 + c1 x + c0 = 0), take log_x(x + a) for a in F_p!
    # Plus for h=3 we get q elements (or q+1 with careful projective construction).
    mod_poly = find_primitive_cubic(p)
    order = p ** 3 - 1
    targets = {(a, 1): a for a in range(p)}
    cur = (1,)
    pts = []
    for k in range(order):
        if cur in targets:
            pts.append(k + 1)  # shift into [1, p^3 - 1]
        cur = poly_mul_mod(cur, (0, 1), mod_poly, p)
    pts.sort()
    assert len(pts) == p and is_b3(pts), (p, len(pts), pts[:10])
    return pts, order


def greedy_b3(limit, bias="first"):
    """Greedy B3 set in [1, limit] using incremental sum tracking."""
    chosen = []
    sums = set()
    candidates = list(range(1, limit + 1))
    if bias == "random":
        rng = random.Random(42)
        rng.shuffle(candidates)
        # Keep chronological order? No, test random priority
    for x in candidates:
        new = {3 * x}
        ok = 3 * x not in sums
        if not ok:
            continue
        for a in chosen:
            s1 = 2 * x + a
            s2 = x + 2 * a
            if s1 in sums or s2 in sums or s1 in new or s2 in new:
                ok = False
                break
            new.add(s1)
            new.add(s2)
        if not ok:
            continue
        n = len(chosen)
        for i in range(n):
            xa = x + chosen[i]
            for j in range(i + 1, n):
                s = xa + chosen[j]
                if s in sums or s in new:
                    ok = False
                    break
                new.add(s)
            if not ok:
                break
        if ok:
            chosen.append(x)
            sums |= new
    chosen.sort()
    return chosen


def clustered_greedy_b3(limit, h, target_clusters=None, seed=7):
    """Try to build a B3 set in [1, limit] packed into few width-h intervals."""
    rng = random.Random(seed)
    num_bins = (limit + h - 1) // h
    if target_clusters is None:
        # Pick K ~ (limit/h)^(1/2) bins concentrated near the top
        target_clusters = list(range(0, num_bins, max(1, int(num_bins ** 0.4))))
    order = []
    for b in target_clusters:
        lo = b * h + 1
        hi = min(limit, (b + 1) * h)
        vals = list(range(lo, hi + 1))
        rng.shuffle(vals)
        order.extend(vals)
    chosen = []
    sums = set()
    for x in order:
        if 3 * x in sums:
            continue
        new = {3 * x}
        ok = True
        for a in chosen:
            s1 = 2 * x + a
            s2 = x + 2 * a
            if s1 in sums or s2 in sums or s1 in new or s2 in new:
                ok = False
                break
            new.add(s1)
            new.add(s2)
        if not ok:
            continue
        n = len(chosen)
        for i in range(n):
            xa = x + chosen[i]
            for j in range(i + 1, n):
                s = xa + chosen[j]
                if s in sums or s in new:
                    ok = False
                    break
                new.add(s)
            if not ok:
                break
        if ok:
            chosen.append(x)
            sums |= new
    chosen.sort()
    return chosen


def d4_profile(pts, H):
    """Exact counts r_4(h) = #{(a,b,c,d) in pts^4 : a+b-c-d=h} and nontrivial version."""
    pair_cnt = Counter()
    n = len(pts)
    for i in range(n):
        a = pts[i]
        for j in range(n):
            pair_cnt[a + pts[j]] += 1
    r4 = Counter()
    for s1, c1 in pair_cnt.items():
        for s2, c2 in pair_cnt.items():
            h = s1 - s2
            if 1 <= h <= H:
                r4[h] += c1 * c2
    # Subtract trivial (overlapping) pairs: a=c -> b-d=h, b=c -> a-d=h, etc.
    # For a B3 set (hence B2), trivial solutions for h in A-A are exactly 4*(m-1) for h != 0!
    diff_set = {b - a for a in pts for b in pts if b > a}
    m = len(pts)
    cov = sum(1 for h in range(1, H + 1) if r4[h] > 0)
    cov_nt = 0
    nt_vals = []
    for h in range(1, H + 1):
        triv = 4 * (m - 1) if h in diff_set else 0
        nt = r4[h] - triv
        if nt > 0:
            cov_nt += 1
        nt_vals.append(nt)
    mean_nt = sum(nt_vals) / H
    max_nt = max(nt_vals) if nt_vals else 0
    hist = Counter(nt_vals)
    return cov / H, cov_nt / H, mean_nt, max_nt, dict(sorted(hist.items())[:8]), diff_set


def probe_a():
    print("=== PROBE A: D4(S) = (S+S)-(S+S) coverage & holes ===")
    cases = []
    for p in (5, 7, 11):
        pts, N = bose_chowla_b3(p)
        cases.append((f"Bose-Chowla p={p} (m={len(pts)}, N={N})", pts, N))
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    cases.append((f"Beltran witness (m={len(w)}, N=4689)", w, 4689))
    g = greedy_b3(4000)
    cases.append((f"Greedy [1,4000] (m={len(g)})", g, 4000))
    for name, pts, N in cases:
        m = len(pts)
        ratio = m / (N ** (1 / 3))
        H_small = max(1, int(round(N ** (2 / 3))))
        H_full = N
        c1, cnt1, mn1, mx1, h1, _ = d4_profile(pts, H_small)
        c2, cnt2, mn2, mx2, h2, diffs = d4_profile(pts, H_full)
        print(f"\n{name}, m/N^(1/3)={ratio:.3f}, |S-S|={len(diffs)} (max {m*(m-1)//2}):")
        print(f"  [1,{H_small} (~N^2/3)]: cov={c1:.3f}, nt_cov={cnt1:.3f}, mean_nt={mn1:.3f}, max_nt={mx1}, hist={h1}")
        print(f"  [1,{H_full} (N)]:       cov={c2:.3f}, nt_cov={cnt2:.3f}, mean_nt={mn2:.3f}, max_nt={mx2}, hist={h2}")

    # Cross-block avoidance on Bose-Chowla p=11 split into low and high halves
    print("\n--- Cross-block holes (low block S1 vs high block S2) ---")
    for name, pts, N in [
        ("Bose-Chowla p=11", *bose_chowla_b3(11)),
        ("Beltran witness", w, 4689),
        ("Greedy [1,4000]", g, 4000),
    ]:
        mid = len(pts) // 2
        S1, S2 = pts[:mid], pts[mid:]
        X1 = max(S1)
        D1 = {b - a for a in S1 for b in S1 if b > a}
        D2 = {b - a for a in S2 for b in S2 if b > a}
        # Verify exact B3 cross-block exclusions:
        two_D1 = {a + b - c - d for a in S1 for b in S1 for c in S1 for d in S1}
        two_D2 = {a + b - c - d for a in S2 for b in S2 for c in S2 for d in S2}
        assert len(D2 & {x for x in two_D1 if x > 0}) == 0
        assert len(D1 & {x for x in two_D2 if x > 0}) == 0
        d2_in_X1 = [d for d in D2 if d <= X1]
        d4_in_X1 = [x for x in two_D2 if 1 <= x <= X1]
        print(
            f"  {name}: |S1|={len(S1)}, |S2|={len(S2)}, X1={X1}, "
            f"|D1|={len(D1)} ({len(D1)/X1:.4f} of X1), "
            f"|D2 ∩ [1,X1]|={len(d2_in_X1)}, "
            f"|D4(S2) ∩ [1,X1]|={len(d4_in_X1)} ({len(d4_in_X1)/X1:.3f} of X1), "
            f"|2D1 ∩ [1,X1]|={sum(1 for x in two_D1 if 1<=x<=X1)/X1:.3f} of X1"
        )


def probe_b():
    print("\n=== PROBE B: Clustering vs ClusterBounds & Clusters.lean ===")
    N = 4000
    h = int(round(N ** (2 / 3)))  # ~252
    sets = [
        ("Greedy [1,4000]", greedy_b3(N)),
        ("Clustered-10 [1,4000]", clustered_greedy_b3(N, h, target_clusters=[0, 2, 4, 6, 8, 10, 12, 14])),
        ("Clustered-half [1,4000]", clustered_greedy_b3(N, h, target_clusters=list(range(0, 16, 2)))),
        ("Dense-4-bins [1,4000]", clustered_greedy_b3(N, h, target_clusters=[0, 4, 9, 14])),
    ]
    pts_bc, N_bc = bose_chowla_b3(13)
    sets.append((f"Bose-Chowla p=13 (N={N_bc})", pts_bc))
    for name, pts in sets:
        cur_N = N_bc if "Bose-Chowla" in name else N
        cur_h = int(round(cur_N ** (2 / 3)))
        m = len(pts)
        clusters, _ = partition_by_width_local(pts, cur_h)
        K = len(clusters)
        sizes = sorted((len(c) for c in clusters), reverse=True)
        max_intra = max(
            (
                len(clusters[l]) * sum(len(c) * (len(c) - 1) for j, c in enumerate(clusters) if j != l)
                for l in range(K)
            ),
            default=0,
        )
        # Neighbor counts at radius d = cur_h, 2*cur_h
        nb1 = [sum(1 for c in pts if abs(c - b) < cur_h) for b in pts]
        nb2 = [sum(1 for c in pts if abs(c - b) < 2 * cur_h) for b in pts]
        gaps = [pts[i + 1] - pts[i] for i in range(m - 1)]
        big_gaps = sum(1 for g in gaps if g >= cur_h)
        print(
            f"  {name}: m={m} ({m/cur_N**(1/3):.3f} N^1/3), h={cur_h}, K={K}, "
            f"sizes[:6]={sizes[:6]}, "
            f"intra/(3h)={max_intra/(3*cur_h):.3f}, "
            f"cubic/(648hK^2)={m**3/(648*cur_h*K*K):.5f}, "
            f"S1/K={m/K:.2f}, "
            f"mean_nb(h)={sum(nb1)/m:.2f}, frac_nb>=2={sum(1 for x in nb1 if x>=2)/m:.2f}, "
            f"big_gaps(>=h)={big_gaps}/{len(gaps)}"
        )


def partition_by_width_local(pts, h):
    buckets = defaultdict(list)
    for a in pts:
        buckets[a // h].append(a)
    xs = sorted(buckets.keys())
    return [buckets[k] for k in xs], xs


def probe_c():
    print("\n=== PROBE C: Extending Beltran's dense chain & pair-window tightness ===")
    w = [
        1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
        2603, 2955, 4081, 4689,
    ]
    # Compute running min and max of A(N)/N^(1/3)
    # Note the minimum of A(N)/N^(1/3) between elements occurs right BEFORE each element a_i (at a_i - 1)!
    min_r = 1e9
    max_r = 0.0
    for i, a in enumerate(w):
        if a > 1:
            r_before = i / ((a - 1) ** (1 / 3))
            min_r = min(min_r, r_before)
        r_at = (i + 1) / (a ** (1 / 3))
        max_r = max(max_r, r_at)
    # Extend greedily up to 30000 taking the earliest admissible integer each time
    ext = list(w)
    sums = {a + b + c for i, a in enumerate(ext) for j, b in enumerate(ext[i:]) for c in ext[i + j :]}
    x = ext[-1] + 1
    while x <= 30000:
        if 3 * x not in sums:
            new = {3 * x}
            ok = True
            for a in ext:
                s1 = 2 * x + a
                s2 = x + 2 * a
                if s1 in sums or s2 in sums or s1 in new or s2 in new:
                    ok = False
                    break
                new.add(s1)
                new.add(s2)
            if ok:
                n = len(ext)
                for i in range(n):
                    xa = x + ext[i]
                    for j in range(i + 1, n):
                        s = xa + ext[j]
                        if s in sums or s in new:
                            ok = False
                            break
                        new.add(s)
                    if not ok:
                        break
            if ok:
                ext.append(x)
                sums |= new
        x += 1
    print(f"Beltran extended greedily to 30000: len={len(ext)} (added {len(ext)-len(w)})")
    # Print ratios at every new point and dyadic windows
    print("  First 15 new points (a, rank, rank/a^(1/3), (rank-1)/(a-1)^(1/3), gap/a^(2/3)):")
    for i in range(len(w), min(len(ext), len(w) + 15)):
        a = ext[i]
        gap = a - ext[i - 1]
        print(
            f"    a={a:6d}, k={i+1:2d}, at={(i+1)/a**(1/3):.3f}, "
            f"before={i/(a-1)**(1/3):.3f}, gap/a^(2/3)={gap/a**(2/3):.3f}"
        )
    # Pair window ratio across scales h
    ext_s = sorted(ext)
    worst_ratios = []
    for h in [10, 50, 100, 250, 500, 1000, 2500, 5000, 10000]:
        ws = sum(
            bisect_left(ext_s, a + b + h) - bisect_left(ext_s, a + b)
            for i, a in enumerate(ext_s)
            for b in ext_s[i:]
        )
        worst_ratios.append((h, ws, round(ws / h, 3)))
    print(f"  Pair-window budget (h, sum, sum/h): {worst_ratios}")
    # Check gap/a^(2/3) summary for whole sequence
    g_norm = [(ext[i] - ext[i - 1]) / (ext[i] ** (2 / 3)) for i in range(1, len(ext))]
    print(f"  Normalized gaps (a_i-a_{{i-1}})/a_i^(2/3): min={min(g_norm):.3f}, median={sorted(g_norm)[len(g_norm)//2]:.3f}, max={max(g_norm):.3f}")
    # Running min after a=1
    run_min = min((i / ((ext[i] - 1) ** (1 / 3)), ext[i] - 1) for i in range(1, len(ext)))
    print(f"  Running min A(N)/N^(1/3) on [1,30000]: {run_min[0]:.4f} at N={run_min[1]}")
    # Running min on [5000, 30000]
    tail_min = min((i / ((ext[i] - 1) ** (1 / 3)), ext[i] - 1) for i in range(len(w), len(ext)))
    print(f"  Running min A(N)/N^(1/3) on [4689,30000]: {tail_min[0]:.4f} at N={tail_min[1]}")


def probe_d():
    print("\n=== PROBE D: Cross-block Fourier moments (SPECTRAL.md check) ===")
    pts, N = bose_chowla_b3(11)
    # Split into two halves
    mid = len(pts) // 2
    S1, S2 = pts[:mid], pts[mid:]
    # Sample frequencies on a fine grid mod 1
    M = 2000
    s1, s2 = len(S1), len(S2)
    ex = ey = exy = ex2 = ey2 = exy2 = ex2y = 0.0
    for j in range(M):
        th = j / M
        z1 = sum(cmath.exp(2j * math.pi * a * th) for a in S1)
        z2 = sum(cmath.exp(2j * math.pi * a * th) for a in S2)
        X = (z1.real * z1.real + z1.imag * z1.imag) / s1
        Y = (z2.real * z2.real + z2.imag * z2.imag) / s2
        ex += X
        ey += Y
        exy += X * Y
        ex2 += X * X
        ey2 += Y * Y
        exy2 += X * Y * Y
        ex2y += X * X * Y
    print(
        f"  Bose-Chowla p=11 split (s1={s1}, s2={s2}), grid M={M}:\n"
        f"    E[X]={ex/M:.3f}, E[Y]={ey/M:.3f}, E[XY]={exy/M:.3f}\n"
        f"    E[X^2]={ex2/M:.3f} (exact {2-1/s1:.3f}), E[Y^2]={ey2/M:.3f} (exact {2-1/s2:.3f})\n"
        f"    E[XY^2]={exy2/M:.3f} (exact {2-1/s2:.3f}), E[X^2Y]={ex2y/M:.3f} (exact {2-1/s1:.3f})"
    )


def main():
    probe_a()
    probe_b()
    probe_c()
    probe_d()


if __name__ == "__main__":
    main()
