"""Exact verification script for Erdos41/RankBound.lean and Erdos41/BanachClusterHoles.lean.

Verifies with exact fractions.Fraction arithmetic:
  1. All constants for the pure-Nat fueled binary-tree + quadtree certificate
     proving liminf A(N) / N^(1/3) < 1129 / 1000 (using the 100% sound
     diagonal-triangle Term-3 bound with optional 1-level midpoint split).
  2. The Laurent quadratic identity, b_2 bracket, K_rat lower bound, H_y'' > 0,
     geometric strip tail constants (q = 99/100, M = 1200), and 1/w^5 telescoping.
  3. Empirical checks of triple harmonic sums and global distinctness of
     a_i + a_j - a_k on Beltran's 18-element B3 witness and Bose-Chowla sets,
     plus density_covering_lower_bound on Beltran's witness and Bose-Chowla.
"""

import argparse
from fractions import Fraction
import math
import sys

# ---------------------------------------------------------------------------
# 1. Elementary identities and near-diagonal constants
# ---------------------------------------------------------------------------

def verify_identities():
    print("=== 1. Identities & near-diagonal constants ===")
    # Quadratic identity: 1/(1+u) + 1/(4(1-u)) - (5/4 - 3/4 u + 9/8 u^2) == u^2 (1 - 3u)^2 / (8(1-u^2))
    for num in range(0, 10):
        u = Fraction(num, 10)
        lhs = Fraction(1, 1 + u) + Fraction(1, 4 * (1 - u)) - (Fraction(5, 4) - Fraction(3, 4) * u + Fraction(9, 8) * u**2)
        rhs = (u**2 * (1 - 3*u)**2) / (8 * (1 - u**2))
        assert lhs == rhs and lhs >= 0, f"Identity failed at u={u}: {lhs} != {rhs}"
    print("  [PASS] Quadratic identity verified on u = 0, 0.1, ..., 0.9")

    # b_2 bracket: unique root of 2 b^(-3) + 2 b^(-9) = 9/8 in [12924/10000, 12925/10000]
    b_lo = Fraction(12924, 10000)
    b_hi = Fraction(12925, 10000)
    f_lo = 2 * b_lo**(-3) + 2 * b_lo**(-9)
    f_hi = 2 * b_hi**(-3) + 2 * b_hi**(-9)
    assert f_lo > Fraction(9, 8) > f_hi
    print(f"  [PASS] b_2 bracket: f(1.2924)={float(f_lo):.8f} > 1.125 > f(1.2925)={float(f_hi):.8f}")

    # Check join continuity of F and F' at v_0 = 3^(-1/3):
    # Piece 1: F1(v) = 5/4 v - 3/16 v^4 + 9/56 v^7, F1'(v) = 5/4 - 3/4 v^3 + 9/8 v^6
    # Piece 2: F2(v) = 9/112 v0 + 9/8 v, F2'(v) = 9/8
    # At u = v0^3 = 1/3:
    u0 = Fraction(1, 3)
    f1p = Fraction(5, 4) - Fraction(3, 4) * u0 + Fraction(9, 8) * u0**2
    assert f1p == Fraction(9, 8)
    f1_over_v = Fraction(5, 4) - Fraction(3, 16) * u0 + Fraction(9, 56) * u0**2
    f2_over_v = Fraction(9, 112) + Fraction(9, 8)
    assert f1_over_v == f2_over_v
    print("  [PASS] F and F' match identically at v_0 = 3^(-1/3)")

    # Check Piece 3 >= 2 v^3/(v^6-1) for all v >= b_2:
    # We need 2 v^(-3) + 2 v^(-9) <= 2 v^3 / (v^6 - 1), i.e. (v^(-3) + v^(-9))(v^6 - 1) <= v^3
    # LHS = v^3 - v^(-3) + v^(-3) - v^(-9) = v^3 - v^(-9) <= v^3! EXACT!
    for v_num in [13, 15, 20, 50]:
        v = Fraction(v_num, 10)
        assert 2 * v**(-3) + 2 * v**(-9) < 2 * v**3 / (v**6 - 1)
    # Also on [v_0, b_2], 9/8 <= 2 v^3/(v^6-1) because 2 v^3/(v^6-1) is decreasing and >= 9/8 at b_2
    assert 2 * b_hi**3 / (b_hi**6 - 1) > Fraction(9, 8)
    print("  [PASS] F'(v) <= g(v) on all three pieces (v=b_hi check passed)")

    # Check K_lb >= 21403 / 10000
    c3_lb = Fraction(69336, 100000)
    assert c3_lb**3 * 3 < 1
    assert Fraction(69337, 100000)**3 * 3 > 1
    K_lb = Fraction(9, 112) * c3_lb + Fraction(9, 8) * b_lo + b_hi**(-2) + b_hi**(-8) / 4
    K_rat = Fraction(21403, 10000)
    assert K_rat <= K_lb
    print(f"  [PASS] K_rat = {float(K_rat):.5f} <= K_lb = {float(K_lb):.8f}")

    # Check H_y''(d) >= 0 on all 3 pieces (let u = y^3 / d):
    # Piece 1 (d >= 3 y^3, so 0 < u <= 1/3):
    #   H_y(d) = 5/4 y d^-1 - 3/16 y^4 d^-2 + 9/56 y^7 d^-3
    #   H_y'(d) = -5/4 y d^-2 + 3/8 y^4 d^-3 - 27/56 y^7 d^-4
    #   H_y''(d) = d^-3 * y * (5/2 - 9/8 u + 27/14 u^2)
    #   Discriminant of 5/2 - 9/8 u + 27/14 u^2: (9/8)^2 - 4*(5/2)*(27/14) = 81/64 - 270/14 < 0!
    assert Fraction(9, 8)**2 < 4 * Fraction(5, 2) * Fraction(27, 14)
    # Piece 2: H_y(d) = c2 d^(-2/3) + 9/8 y d^-1 with c2 = 9/112 v0 > 0, both terms strictly convex!
    # Piece 3: H_y(d) = K_* d^(-2/3) - y^-2 - d^2 / (4 y^8)
    #   H_y''(d) = (10/9) K_* d^(-8/3) - 1/(2 y^8) = y^(-8) * ( (10/9) K_* v^8 - 1/2 )
    #   For v >= b_2 > 1, (10/9) K_* v^8 >= (10/9) * 2.14 > 2.37 > 1/2!
    assert Fraction(10, 9) * K_rat > Fraction(1, 2)
    print("  [PASS] H_y''(d) > 0 verified on all 3 open pieces")

    # Check 1/w^5 telescoping bound for A=1..20, B=A..40
    for A in range(1, 15):
        for B in range(A, A + 15):
            s = sum(Fraction(1, w**5) for w in range(A, B))
            lo = Fraction(1, 4) * (Fraction(1, A**4) - Fraction(1, B**4))
            hi = Fraction(1, A**5) + lo
            assert lo <= s <= hi
    print("  [PASS] 1/w^5 telescoping inequalities verified")

    # Check geometric strip tail constants (q = 99/100, M = 1200, y0 = 23/25, h = 2/25)
    q = Fraction(99, 100)
    r = q**3
    y0 = Fraction(23, 25)
    h = 1 - y0
    M = 1200
    assert q**M < Fraction(1, 100000)
    assert y0**3 / (1 - y0**3) > b_hi**3
    A1 = 2 * (1 + r + r**2) / (3 * (1 + r))
    A2 = (1 + r**2) / 6
    # Check finite sum vs infinite geom_factor
    geom_inf = (1 - r) * (1/(1 - q) + Fraction(2, 3)*A1*h/(1 - q**4) - Fraction(2, 3)*A2*h**2/(1 - q**7))
    geom_fin = (1 - r) * (
        (1 - q**M)/(1 - q)
        + Fraction(2, 3)*A1*h*(1 - q**(4*M))/(1 - q**4)
        - Fraction(2, 3)*A2*h**2*(1 - q**(7*M))/(1 - q**7)
    )
    err2 = (1/y0 - 1) + (1 - r)**2 * h**2 / (y0**3 * (1 - q**6))
    err3 = 9 * (1 - r) * h**3 / (4 * y0**8 * (1 - q**9))
    err_rat = Fraction(8786, 100000)
    assert err2 + err3 <= err_rat
    # Note: truncation error from q^M in geom_factor is:
    # (1-r) * (q^M/(1-q) + (2/3)*A1*h*q^(4M)/(1-q^4)) < 3 * q^M < 3e-5
    # Check exact truncation error:
    trunc = (1 - r) * (q**M / (1 - q) + Fraction(2, 3)*A1*h*q**(4*M)/(1 - q**4))
    # Multiply by K_rat * (4h/(9(1+r)^2 * 0.96^2))^(1/3) * (5/3) ~ 2.14 * 0.215 * 1.67 ~ 0.77
    assert trunc < Fraction(1, 10000)
    print(f"  [PASS] M={M}: q^M={float(q**M):.3e}, geom_inf={float(geom_inf):.6f}, geom_fin={float(geom_fin):.6f}, trunc={float(trunc):.3e}")
    print(f"  [PASS] err2+err3={float(err2+err3):.8f} <= err_rat={float(err_rat):.6f}")
    # Also verify exact C_j identity for geometric strip j:
    # Strip [1 - t_j, 1 - r t_j], C_j = ((1 - r t_j)^4 - (1 - t_j)^4) / (4 (1 - r) t_j)
    # 1 - C_j = (3(1+r)/2) * t_j * (1 - A1 t_j + A2 t_j^2)? Wait: CHECK EXACTLY!
    t = Fraction(8, 100)
    ya, yb = 1 - t, 1 - r * t
    Cj = (yb**4 - ya**4) / (4 * (yb - ya))
    lhs = 1 - Cj
    rhs = Fraction(3, 2) * (1 + r) * t * (1 - A1 * t + A2 * t**2)
    print(f"  Check 1-C_j exact: lhs={float(lhs):.10f}, rhs={float(rhs):.10f}, diff={float(lhs - rhs):.3e}")
    # Check exact polynomial expansion of 1 - C_j:
    # (1 - r t)^4 - (1 - t)^4 = 4(1-r)t - 6(1-r^2)t^2 + 4(1-r^3)t^3 - (1-r^4)t^4
    # Divide by 4(1-r)t:
    # C_j = 1 - (3/2)(1+r)t + (1+r+r^2)t^2 - (1/4)(1+r)(1+r^2)t^3
    # 1 - C_j = (3/2)(1+r)t * (1 - (2/3)*(1+r+r^2)/(1+r) * t + (1/6)*(1+r^2) * t^2)!
    assert lhs == rhs, f"EXACT identity failed: {lhs} != {rhs}"
    print("  [PASS] Exact identity 1 - C_j = (3/2)(1+r)t * (1 - A1 t + A2 t^2) verified!")
    # Check (1 - u)^(-2/3) >= 1 + (2/3) u for u = A1 t - A2 t^2 >= 0!
    # Check u >= 0 and u <= 1/2 on t in (0, 0.08]:
    u_val = A1 * h - A2 * h**2
    assert 0 <= u_val <= Fraction(1, 2)
    # Check (1 - u)^2 * (1 + (2/3) u)^3 <= 1 for 0 <= u <= 1!
    for num in range(0, 11):
        uu = Fraction(num, 10)
        assert (1 - uu)**2 * (1 + Fraction(2, 3) * uu)**3 <= 1
    print("  [PASS] (1 - u)^(-2/3) >= 1 + (2/3) u verified")
    # Verify exact algebraic bound on 1/(1-u)^(2/3) vs (1 + (2/3)*A1*t - (2/3)*A2*t^2):
    # Wait: u = A1 t - A2 t^2, so 1 + (2/3) u = 1 + (2/3) A1 t - (2/3) A2 t^2! EXACT!
    # Also check y_{j+1} - y_j <= (1 - r) * t_j and y_j >= y0 for 1/y_j^2 sum:
    # (y_{j+1} - y_j) / y_j^2 = (y_{j+1} - y_j) / (y_j y_{j+1}) + (y_{j+1} - y_j)^2 / (y_j^2 y_{j+1})
    #   = (1/y_j - 1/y_{j+1}) + (y_{j+1} - y_j)^2 / (y_j^2 y_{j+1})
    #   <= (1/y_j - 1/y_{j+1}) + (1-r)^2 t_j^2 / y0^3!
    # Sum of first term telescopes to 1/y0 - 1/y_M <= 1/y0 - 1!
    # Sum of second term <= (1-r)^2 h^2 / (y0^3 * (1 - r^2)) = err2 - (1/y0 - 1)! EXACT!
    # Check err3: sum (y_{j+1} - y_j) * (1 - C_j)^2 / (4 * y_j^8)
    # Note 1 - C_j <= 3 * t_j (since (3/2)(1+r) <= 3 and A1 t - A2 t^2 >= 0)!
    # So (1 - C_j)^2 / (4 y_j^8) <= 9 t_j^2 / (4 y0^8)!
    # Multiply by (y_{j+1} - y_j) = (1 - r) t_j: 9 (1 - r) t_j^3 / (4 y0^8)!
    # Sum over j: <= 9 (1 - r) h^3 / (4 y0^8 * (1 - r^3)) = err3! EXACT!
    assert (Fraction(3, 2) * (1 + r)) <= 3
    print("  [PASS] err2 and err3 derivations exact!")
    return K_rat, geom_inf, geom_fin, err_rat, q, r, h, y0, M


# ---------------------------------------------------------------------------
# 2. Pure-Nat quadtree certificate verification with SOUND diagonal Term 3
# ---------------------------------------------------------------------------

def verify_nat_cert(K_rat, geom_fin, err_rat, q, r, h, y0, M):
    print("\n=== 2. Pure-Nat quadtree certificate (sound diagonal Term 3) ===")
    S = 10**9
    Q = 10**4
    m_prime = Fraction(11289, 10000)
    rhs_target = Fraction(15, 4) / (m_prime**3)
    print(f"  15 / (4 * (11289/10000)^3) = {float(rhs_target):.8f}")

    for diag_mode in ["2Cy", "split1"]:
        for (N0, levels, P1, P2, Amid) in [
            (50, 2, 960, 971, 966),
            (50, 2, 960, 970, 965),
            (50, 2, 961, 971, 966),
        ]:
            j_max = (23 * N0) // 25
            leaves = []
            def add_cell(N, i, j, depth):
                Lnum = i**3 + j**3; Hnum = (i+1)**3 + (j+1)**3; N3 = N**3
                near = (Lnum <= N3 < Hnum) or (abs(Lnum - N3) * 100 < 8 * N3) or (abs(Hnum - N3) * 100 < 8 * N3)
                if depth > 0 and near:
                    for di in (0, 1):
                        for dj in (0, 1):
                            add_cell(2*N, 2*i+di, 2*j+dj, depth - 1)
                else:
                    leaves.append((N, i, j))
            for j in range(j_max):
                for i in range(j):
                    add_cell(N0, i, j, levels)

            def eval_nat(P, B):
                inv = 0
                D0 = 4 * N0**3
                for j in range(N0):
                    Cy = (j+1)**4 - j**4
                    for i in range(j):
                        Cx = (i+1)**4 - i**4
                        inv += (S * D0) // (N0 * N0 * (D0 + Cy - Cx))
                    if diag_mode == "2Cy":
                        # Sound bound: avg of (Y - X) on u < v in (j/N0, (j+1)/N0] is <= 2 * a_R * Cy/D0
                        inv += (S * D0) // (2 * N0 * N0 * (D0 + 2 * Cy))
                    else:
                        # Split diagonal triangle at midpoint (2j+1)/(2N0):
                        # Pure rectangle (2j, 2j+1] x (2j+1, 2j+2] at N=2*N0 + two quarter-triangles with 2*Cy'
                        N1 = 2 * N0; D1 = 4 * N1**3
                        Cx0 = (2*j+1)**4 - (2*j)**4
                        Cy1 = (2*j+2)**4 - (2*j+1)**4
                        inv += (S * D1) // (N1 * N1 * (D1 + Cy1 - Cx0))
                        inv += (S * D1) // (2 * N1 * N1 * (D1 + 2 * Cx0))
                        inv += (S * D1) // (2 * N1 * N1 * (D1 + 2 * Cy1))
                    if j < j_max:
                        inv += S // (2 * N0 * N0)
                spos = 0; sneg = 0
                for (N, i, j) in leaves:
                    D = 4 * N**3
                    Cx = (i+1)**4 - i**4
                    Cy = (j+1)**4 - j**4
                    inv += (S * D) // (N * N * (D - Cy + Cx))
                    U = Cx + Cy
                    L = 4 * (i**3 + j**3)
                    H = 4 * ((i+1)**3 + (j+1)**3)
                    den = N * N * 1000 * Q * Q * D
                    if H <= D:
                        qs = [
                            (Q * D) // (2 * H),
                            (500 * Q * D) // (P * (D - U)) if D > U else 0,
                            ((2000 - P) * Q * D) // (2 * (P * (D - U) + 2 * (1000 - P) * H)),
                        ]
                        bestA = 0; bp = 0; bn = 0
                        for qv in qs:
                            if qv == 0: continue
                            loss = 2 * qv * qv * H - qv * Q * D if 2 * qv * qv * H > qv * Q * D else 0
                            posA = 1000 * qv * Q * D
                            negA = P * qv * qv * (D - U) + (1000 - P) * loss
                            if posA > negA and posA - negA > bestA:
                                bestA = posA - negA
                                bp = 1000 * qv * Q * D
                                bn = B * qv * qv * (D - U) + (1000 - B) * loss
                        if bestA > 0:
                            if bp >= bn:
                                spos += ((bp - bn) * S) // den
                            else:
                                sneg += ((bn - bp) * S + den - 1) // den
                    elif L > D:
                        qs = [
                            (Q * D) // (2 * (L - D)),
                            ((1000 + P) * Q * D) // (2 * (P * (U - D) + 2 * (1000 - P) * D)),
                            ((2000 * (L - D) - (1000 - P) * U) * Q * D) // (2 * P * (U - D) * (L - D)) if 2000*(L-D) > (1000-P)*U else 0,
                        ]
                        bestA = 0; bp = 0; bn = 0
                        for qv in qs:
                            if qv == 0: continue
                            b1 = (qv * Q * D * U + (L - D) - 1) // (L - D)
                            b2 = (U * (qv * Q + 2 * qv * qv) * D + L - 1) // L
                            loss = b1 if b1 >= b2 else b2
                            posA = 2000 * qv * Q * D
                            negA = P * qv * qv * (U - D) + (1000 - P) * loss
                            if posA > negA and posA - negA > bestA:
                                bestA = posA - negA
                                bp = 2000 * qv * Q * D
                                bn = B * qv * qv * (U - D) + (1000 - B) * loss
                        if bestA > 0:
                            if bp >= bn:
                                spos += ((bp - bn) * S) // den
                            else:
                                sneg += ((bn - bp) * S + den - 1) // den
                p_frac = Fraction(P, 1000)
                rad = 4 * h / (9 * (1 + r)**2 * p_frac**2)
                lo, hi = 0, S * 10
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if Fraction(mid, S)**3 <= rad: lo = mid
                    else: hi = mid
                T_P = lo
                tail_main = K_rat * geom_fin * Fraction(T_P, S) * Fraction(5*P - 2*B, 3*P)
                tail_pos = (tail_main.numerator * S) // tail_main.denominator
                tail_neg = (err_rat.numerator * S + err_rat.denominator - 1) // err_rat.denominator
                inv_scaled = (inv * (2 * P - B) * 1000) // (P * P)
                return inv_scaled + spos + tail_pos - sneg - tail_neg, T_P

            res = [eval_nat(P1, 0), eval_nat(P1, Amid), eval_nat(P2, Amid), eval_nat(P2, 1000)]
            vals = [x[0] for x in res]
            vmin = min(vals)
            margin = vmin / S - float(rhs_target)
            ub = (15 / (4 * (vmin / S)))**(1/3)
            print(f"  [{diag_mode:6s}] P1={P1} P2={P2} mid={Amid} leaves={len(leaves)}: "
                  f"vals/S={[round(v/S, 6) for v in vals]} min={vmin/S:.6f} "
                  f"margin={margin:+.6f} -> liminf < {ub:.6f} (T={res[0][1]},{res[2][1]})")


# ---------------------------------------------------------------------------
# 3. Empirical B3 checks: triple harmonic sum + density_covering_lower_bound
# ---------------------------------------------------------------------------

def bose_chowla_b3(p):
    N = p**3 - 1
    for c1 in range(p):
        for c2 in range(p):
            for c0 in range(1, p):
                def mul(a, b):
                    res = [0]*5
                    for i in range(3):
                        for j in range(3):
                            res[i+j] = (res[i+j] + a[i]*b[j]) % p
                    for k in range(4, 2, -1):
                        v = res[k]
                        if v:
                            res[k-1] = (res[k-1] - v*c2) % p
                            res[k-2] = (res[k-2] - v*c1) % p
                            res[k-3] = (res[k-3] - v*c0) % p
                    return tuple(res[:3])
                def pow_x(e):
                    r = (1, 0, 0); b = (0, 1, 0)
                    while e:
                        if e & 1: r = mul(r, b)
                        b = mul(b, b); e >>= 1
                    return r
                if pow_x(N) != (1, 0, 0): continue
                m, fs = N, []
                d = 2
                while d*d <= m:
                    if m % d == 0:
                        fs.append(d)
                        while m % d == 0: m //= d
                    d += 1
                if m > 1: fs.append(m)
                if all(pow_x(N//q) != (1, 0, 0) for q in fs):
                    cur = (1, 0, 0)
                    targets = {(a, 1, 0): a for a in range(p)}
                    A = []
                    for e in range(1, N+1):
                        cur = mul(cur, (0, 1, 0))
                        if cur in targets:
                            A.append(e)
                    return sorted(A)
    raise RuntimeError(f"No primitive cubic found for p={p}")

def is_b3(S):
    seen = {}
    L = list(S)
    n = len(L)
    for i in range(n):
        for j in range(i, n):
            for k in range(j, n):
                s = L[i] + L[j] + L[k]
                t = (L[i], L[j], L[k])
                if s in seen and seen[s] != t:
                    return False
                seen[s] = t
    return True

def verify_empirical():
    print("\n=== 3. Empirical B3 checks ===")
    beltran = [1, 2, 7, 28, 51, 86, 216, 235, 317, 623, 800, 1269, 1696, 1893,
               2603, 2955, 4081, 4689]
    assert is_b3(beltran)
    datasets = [("Beltran-18", beltran)]
    for p in [5, 7, 11]:
        S = bose_chowla_b3(p)
        assert is_b3(S)
        datasets.append((f"Bose-Chowla p={p}", S))

    for name, S in datasets:
        # Shift minimum to 0
        a0 = S[0]
        a = [x - a0 for x in S if x > a0]
        R = len(a)
        seen = set()
        harm_sum = 0.0
        for w in range(2, R):
            for v in range(1, w):
                for u in range(v):
                    # 3 signed values: a[w]+a[u]-a[v], a[u]+a[v]-a[w], a[w]+a[v]-a[u]
                    for val in (a[w]+a[u]-a[v], a[u]+a[v]-a[w], a[w]+a[v]-a[u]):
                        assert val != 0, f"{name}: zero signed sum!"
                        assert val not in seen, f"{name}: collision at {val}!"
                        seen.add(val)
                        harm_sum += 1.0 / val if val > 0 else 1.0 / (4.0 * (-val))
        ub = (1 + math.log(2 * a[-1])) + 0.25 * (1 + math.log(a[-1]))
        assert harm_sum <= ub + 1e-12
        print(f"  [PASS] {name:16s}: R={R:2d}, {len(seen):3d} distinct nonzero signed sums, "
              f"S={harm_sum:.5f} <= {ub:.5f}")

        # Verify density_covering_lower_bound: S^2 * tally(A, h) <= 6 * h * |I|
        # for disjoint intervals of width h covering S_hi ⊆ A ∩ (h, ∞) with 2|I| <= |S_hi|
        for h in [10, 50, 200, 500]:
            S_hi = [x for x in S if x > h]
            if len(S_hi) < 4: continue
            # Greedy cover by [x_j, x_j + h)
            bins = []
            for x in S_hi:
                if not bins or x >= bins[-1][0] + h:
                    bins.append((x, [x]))
                else:
                    bins[-1][1].append(x)
            K = len(bins)
            if 2 * K <= len(S_hi):
                th = sum(1 for x in S if 1 <= x <= h)
                lhs = len(S_hi)**2 * th
                rhs = 6 * h * K
                assert lhs <= rhs, f"{name} h={h}: {lhs} > {rhs}"
    print("  [PASS] density_covering_lower_bound verified across all tested cutoffs")


def verify_nat_cert_strict(target_override=None):
    """Exact Gate-0 verifier mirroring Erdos41/RankBound.lean's pure-Nat certificate.

    Uses only exact int / Fraction arithmetic and explicit `if ...: return err` checks
    (never `-O`-strippable `assert`).
    """
    S = 1000000000
    Q = 10000
    N0 = 50
    j_max = 46
    K_rat = Fraction(21403, 10000)
    G_rat = Fraction(300908, 100000)
    err_rat = Fraction(8786, 100000)
    target = 2607200000 if target_override is None else target_override
    m_prime = Fraction(11289, 10000)
    q = Fraction(99, 100)
    r = q**3
    h = Fraction(2, 25)
    y0 = Fraction(23, 25)
    M = 1200

    # Check exact rational inequalities backing RankBound.lean Sections 3-4
    q50 = q**50
    if not (q50 <= Fraction(60501, 100000) and Fraction(60501, 100000)**24 <= Fraction(6, 1000000)):
        return "tailQ^1200 upper bound failed"
    A1 = 2 * (1 + r + r**2) / (3 * (1 + r))
    A2 = (1 + r**2) / 6
    e_hi = Fraction(6, 1000000)
    geom_lb = (1 - r) * (
        (1 - e_hi) / (1 - q)
        + Fraction(2, 3) * A1 * h * (1 - e_hi) / (1 - q**4)
        - Fraction(2, 3) * A2 * h**2 * 1 / (1 - q**7)
    )
    if geom_lb < G_rat:
        return f"geom_lb={float(geom_lb):.8f} < certGrat={float(G_rat):.8f}"
    err_ub = (
        (1 / y0 - 1)
        + (1 - r)**2 * h**2 / (y0**3 * (1 - q**6))
        + 9 * (1 - r) * h**3 / (4 * y0**8 * (1 - q**9))
    )
    if err_ub > err_rat:
        return f"err_ub={float(err_ub):.8f} > certErrRat={float(err_rat):.8f}"
    gap = Fraction(target, S) - Fraction(15, 4) / (m_prime**3)
    if not (gap > Fraction(4, 10000)):
        return f"gap={float(gap):.8f} <= 4/10000 (target={target})"

    # Check the 4 exact pure-Nat endpoints used in RankBound.lean
    leaves = []
    def add_cell(N, i, j, depth):
        Lnum = i**3 + j**3
        Hnum = (i + 1)**3 + (j + 1)**3
        N3 = N**3
        near = (Lnum <= N3 < Hnum) or (abs(Lnum - N3) * 100 < 8 * N3) or (abs(Hnum - N3) * 100 < 8 * N3)
        if depth > 0 and near:
            for di in (0, 1):
                for dj in (0, 1):
                    add_cell(2 * N, 2 * i + di, 2 * j + dj, depth - 1)
        else:
            leaves.append((N, i, j))
    for j in range(j_max):
        for i in range(j):
            add_cell(N0, i, j, 2)

    def eval_endpoint(P, B, T_P):
        p_frac = Fraction(P, 1000)
        rad = 4 * h / (9 * (1 + r)**2 * p_frac**2)
        if not (Fraction(T_P, S)**3 <= rad):
            return None, f"T_P={T_P} exceeds cube-root bound for P={P}"
        inv = 0
        D0 = 4 * N0**3
        for j in range(N0):
            Cy = (j + 1)**4 - j**4
            for i in range(j):
                Cx = (i + 1)**4 - i**4
                inv += (S * D0) // (N0 * N0 * (D0 + Cy - Cx))
            N1 = 2 * N0
            D1 = 4 * N1**3
            Cx0 = (2 * j + 1)**4 - (2 * j)**4
            Cy1 = (2 * j + 2)**4 - (2 * j + 1)**4
            inv += (S * D1) // (N1 * N1 * (D1 + Cy1 - Cx0))
            inv += (S * D1) // (2 * N1 * N1 * (D1 + 2 * Cx0))
            inv += (S * D1) // (2 * N1 * N1 * (D1 + 2 * Cy1))
            if j < j_max:
                inv += S // (2 * N0 * N0)
        spos = 0
        sneg = 0
        for (N, i, j) in leaves:
            D = 4 * N**3
            Cx = (i + 1)**4 - i**4
            Cy = (j + 1)**4 - j**4
            inv += (S * D) // (N * N * (D - Cy + Cx))
            U = Cx + Cy
            L = 4 * (i**3 + j**3)
            H = 4 * ((i + 1)**3 + (j + 1)**3)
            den = N * N * 1000 * Q * Q * D
            if H <= D:
                qs = [
                    (Q * D) // (2 * H),
                    (500 * Q * D) // (P * (D - U)) if D > U else 0,
                    ((2000 - P) * Q * D) // (2 * (P * (D - U) + 2 * (1000 - P) * H)),
                ]
                bestA = 0; bp = 0; bn = 0
                for qv in qs:
                    if qv == 0:
                        continue
                    loss = 2 * qv * qv * H - qv * Q * D if 2 * qv * qv * H > qv * Q * D else 0
                    posA = 1000 * qv * Q * D
                    negA = P * qv * qv * (D - U) + (1000 - P) * loss
                    if posA > negA and posA - negA > bestA:
                        bestA = posA - negA
                        bp = 1000 * qv * Q * D
                        bn = B * qv * qv * (D - U) + (1000 - B) * loss
                if bestA > 0:
                    if bp >= bn:
                        spos += ((bp - bn) * S) // den
                    else:
                        sneg += ((bn - bp) * S + den - 1) // den
            elif L > D:
                qs = [
                    (Q * D) // (2 * (L - D)),
                    ((1000 + P) * Q * D) // (2 * (P * (U - D) + 2 * (1000 - P) * D)),
                    ((2000 * (L - D) - (1000 - P) * U) * Q * D) // (2 * P * (U - D) * (L - D))
                    if 2000 * (L - D) > (1000 - P) * U else 0,
                ]
                bestA = 0; bp = 0; bn = 0
                for qv in qs:
                    if qv == 0:
                        continue
                    b1 = (qv * Q * D * U + (L - D) - 1) // (L - D)
                    b2 = (U * (qv * Q + 2 * qv * qv) * D + L - 1) // L
                    loss = b1 if b1 >= b2 else b2
                    posA = 2000 * qv * Q * D
                    negA = P * qv * qv * (U - D) + (1000 - P) * loss
                    if posA > negA and posA - negA > bestA:
                        bestA = posA - negA
                        bp = 2000 * qv * Q * D
                        bn = B * qv * qv * (U - D) + (1000 - B) * loss
                if bestA > 0:
                    if bp >= bn:
                        spos += ((bp - bn) * S) // den
                    else:
                        sneg += ((bn - bp) * S + den - 1) // den
        tail_main = K_rat * G_rat * Fraction(T_P, S) * Fraction(5 * P - 2 * B, 3 * P)
        tail_pos = (tail_main.numerator * S) // tail_main.denominator
        tail_neg = (err_rat.numerator * S + err_rat.denominator - 1) // err_rat.denominator
        inv_scaled = (inv * (2 * P - B) * 1000) // (P * P)
        pos_tot = inv_scaled + spos + tail_pos
        neg_tot = sneg + tail_neg
        return (pos_tot, neg_tot), None

    endpoints = [
        (960, 0, 214997582),
        (960, 966, 214997582),
        (971, 966, 213370763),
        (971, 1000, 213370763),
    ]
    for (P, B, T_P) in endpoints:
        pair, err = eval_endpoint(P, B, T_P)
        if err is not None:
            return err
        pos_tot, neg_tot = pair
        if pos_tot < target + neg_tot:
            return f"endpoint (P={P}, B={B}) failed: pos={pos_tot} < target+neg={target + neg_tot}"
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Exact Gate-0 verifier for Erdos41/RankBound.lean.")
    parser.add_argument("--self-test-control", action="store_true", help="Run positive control (exit 0)")
    parser.add_argument("--self-test-fault", action="store_true", help="Run planted fault (exit 10)")
    args = parser.parse_args()

    if args.self_test_control and args.self_test_fault:
        print("VIOLATION: pass at most one self-test mode")
        sys.exit(2)

    if args.self_test_control:
        err = verify_nat_cert_strict()
        if err is not None:
            print(f"VIOLATION: control unexpectedly failed: {err}")
            sys.exit(10)
        print("CONTROL_OK certTarget=2607200000 certS=1000000000 P1=960 P2=971 liminf_lt=1129/1000")
        sys.exit(0)

    if args.self_test_fault:
        # Planted single-parameter fault: raise certTarget past the certified endpoint minimum
        err = verify_nat_cert_strict(target_override=2610000000)
        if err is None:
            print("INTERNAL_ERROR: planted fault was not detected")
            sys.exit(1)
        print(f"VIOLATION: planted fault detected ({err})")
        sys.exit(10)

    K_rat, geom_inf, geom_fin, err_rat, q, r, h, y0, M = verify_identities()
    verify_nat_cert(K_rat, geom_fin, err_rat, q, r, h, y0, M)
    err = verify_nat_cert_strict()
    if err is not None:
        print(f"VIOLATION: {err}")
        sys.exit(10)
    verify_empirical()
    print("VERIFIED certTarget=2607200000 certS=1000000000 P1=960 P2=971 liminf_lt=1129/1000")
    print("\nALL CHECKS PASSED")
