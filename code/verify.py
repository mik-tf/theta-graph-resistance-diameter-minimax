"""High-precision numerical and exact rational verification for even Theta graph resistance diameter minimax.

Uses pure NumPy, mpmath (dps=50), and Python stdlib fractions; no scipy or sympy dependency.
"""
from fractions import Fraction
import sys
import numpy as np
import mpmath as mp

mp.mp.dps = 50


def theta_diam_numpy(lengths, edge_conductances):
    n = 2 + sum(L - 1 for L in lengths)
    Lmat = np.zeros((n, n), dtype=float)
    idx = 2
    ptr = 0
    for L in lengths:
        prev = 0
        for r in range(L):
            nxt = 1 if r == L - 1 else idx
            if r < L - 1:
                idx += 1
            c = float(edge_conductances[ptr])
            ptr += 1
            Lmat[prev, prev] += c
            Lmat[nxt, nxt] += c
            Lmat[prev, nxt] -= c
            Lmat[nxt, prev] -= c
            prev = nxt
    invLg = np.linalg.inv(Lmat[1:, 1:])
    max_r = 0.0
    max_pair = None
    for u in range(n):
        for v in range(u + 1, n):
            if u == 0:
                r = float(invLg[v - 1, v - 1])
            else:
                r = float(invLg[u - 1, u - 1] + invLg[v - 1, v - 1] - 2.0 * invLg[u - 1, v - 1])
            if r > max_r:
                max_r = r
                max_pair = (u, v)
    return max_r, max_pair


def theta_diam_mpmath(lengths, edge_conductances):
    n_g = 1 + sum(L - 1 for L in lengths)  # s=0 grounded; t is n_g - 1
    t_idx = n_g - 1
    Lg = mp.zeros(n_g, n_g)
    idx = 0
    ptr = 0
    for L in lengths:
        prev = -1
        for r in range(L):
            nxt = t_idx if r == L - 1 else idx
            if r < L - 1:
                idx += 1
            c = mp.mpf(edge_conductances[ptr])
            ptr += 1
            if prev >= 0:
                Lg[prev, prev] += c
            if nxt >= 0:
                Lg[nxt, nxt] += c
            if prev >= 0 and nxt >= 0:
                Lg[prev, nxt] -= c
                Lg[nxt, prev] -= c
            prev = nxt
    invL = Lg ** (-1)
    max_r = mp.mpf("0")
    r_st = invL[t_idx, t_idx]
    for u in range(-1, n_g):
        for v in range(u + 1, n_g):
            if u == -1:
                r = invL[v, v]
            else:
                r = invL[u, u] + invL[v, v] - 2 * invL[u, v]
            if r > max_r:
                max_r = r
    return max_r, r_st


def predicted_mp(lengths):
    A = mp.mpf(lengths[0])
    B2 = sum(mp.mpf(L) ** 2 for L in lengths[1:])
    B = mp.sqrt(B2)
    S = A ** 2 + B2
    if A ** 2 <= B2:
        regime = "boundary" if A ** 2 == B2 else "balanced"
        val = S / 2
        budgets = [mp.mpf(L) ** 2 / S for L in lengths]
    else:
        regime = "dominant"
        val = (A + B) ** 2 / 4
        budgets = [A / (A + B)] + [mp.mpf(L) ** 2 / (B * (A + B)) for L in lengths[1:]]
    edge_c = []
    for L, b in zip(lengths, budgets):
        ci = b / L
        edge_c.extend([ci] * L)
    return regime, val, budgets, edge_c


def verify_benchmarks():
    print("=== 1. Benchmark Verification (mpmath dps=50 & numpy) ===")
    cases = [
        [2, 2, 2],
        [4, 4, 4],
        [6, 6, 6, 4],
        [10, 8, 6],
        [6, 4, 4, 2],
        [4, 2, 2],
        [6, 2, 2],
        [8, 2, 2],
        [8, 2, 2, 2],
        [12, 6, 6, 6],
    ]
    max_mp_err = mp.mpf("0")
    max_np_err = 0.0
    for lengths in cases:
        regime, pred, budgets, edge_c = predicted_mp(lengths)
        diam_mp, r_st = theta_diam_mpmath(lengths, edge_c)
        diam_np, _ = theta_diam_numpy(lengths, [float(x) for x in edge_c])
        err_mp = abs(diam_mp - pred)
        err_np = abs(diam_np - float(pred))
        max_mp_err = max(max_mp_err, err_mp)
        max_np_err = max(max_np_err, err_np)
        assert err_mp < mp.mpf("1e-45"), f"mpmath mismatch on {lengths}: {err_mp}"
        assert err_np < 1e-12, f"numpy mismatch on {lengths}: {err_np}"
        print(
            f"{str(lengths):<16} regime={regime:<9} pred={mp.nstr(pred, 16):<20} "
            f"mp_err<=1e-45 np_err<=1e-12 R_st={mp.nstr(r_st, 10)}"
        )
    print("BENCHMARKS_PASS (max_mp_err<=1e-45, max_np_err<=1e-12)")


def verify_exact_rational_identities():
    print("\n=== 2. Exact Rational Grid & Odd-Length Theta(3,3,3) Check ===")
    # Check distinct-branch and same-branch rational formulas on sample grid
    for Ti_n, Tj_n, Qi_n in [(12, 12, 6), (20, 8, 5), (17, 13, 4)]:
        Ti = Fraction(Ti_n)
        Tj = Fraction(Tj_n)
        Qi = Fraction(Qi_n)
        H_d = Ti * Tj / (Ti + Tj) - Fraction(1, 5)
        for num_x in range(0, 7):
            for num_y in range(0, 7):
                x = Fraction(num_x, 6)
                y = Fraction(num_y, 6)
                val = Ti * x * (1 - x) + Tj * y * (1 - y) + H_d * (x - y) ** 2
                assert val <= (Ti + Tj) / 4
                if x == Fraction(1, 2) and y == Fraction(1, 2):
                    assert val == (Ti + Tj) / 4
                else:
                    assert val < (Ti + Tj) / 4
        H_s = Ti * Qi / (Ti + Qi)
        for num_d in range(0, 11):
            d = Fraction(num_d, 10)
            assert Ti * d * (1 - d) + H_s * d ** 2 <= (Ti + Qi) / 4

    # Exact rational evaluation for odd Theta(3,3,3) with (c_out, c_mid) = (7/60, 1/10)
    r_out = Fraction(60, 7)
    r_mid = Fraction(10, 1)
    T3 = 2 * r_out + r_mid
    H3 = T3 / 3
    s1 = r_out / T3
    s2 = 1 - s1
    R_opp = T3 * s1 * (1 - s1) + T3 * s2 * (1 - s2) + H3 * (s1 - s2) ** 2
    R_s_v2 = T3 * s2 * (1 - s2) + H3 * s2 ** 2
    R_v1_v2 = T3 * (s2 - s1) * (1 - (s2 - s1)) + H3 * (s2 - s1) ** 2
    assert R_opp == Fraction(5170, 399)
    assert R_opp > R_s_v2 and R_opp > R_v1_v2
    assert R_opp < Fraction(13, 1) < Fraction(27, 2)
    print(f"EXACT_RATIONAL_PASS: Theta(3,3,3) non-uniform={R_opp} < 13 < 27/2")


def verify_random_simplex():
    print("\n=== 3. Random Simplex Trials (300 per graph) ===")
    rng = np.random.default_rng(20261230)
    test_graphs = [[2, 2, 2], [4, 4, 4], [4, 2, 2], [10, 8, 6], [8, 2, 2, 2]]
    n_trials = 300
    for lengths in test_graphs:
        _, pred, _, _ = predicted_mp(lengths)
        pred_f = float(pred)
        m = sum(lengths)
        min_ratio = float("inf")
        for _ in range(n_trials):
            c = rng.dirichlet(np.ones(m))
            diam, _ = theta_diam_numpy(lengths, c)
            ratio = diam / pred_f
            if ratio < min_ratio:
                min_ratio = ratio
            assert diam >= pred_f - 1e-11, f"Lower bound violated on {lengths}: {diam} < {pred_f}"
        print(f"{str(lengths):<16} trials={n_trials} min(diam/opt)={min_ratio:.6f} >= 1.0 PASS")


def verify_tilt_and_phase_transition():
    print("\n=== 4. Pole-Tilt Family, Phase Transition, & Odd Theta(3,3,3) ===")
    _, pred, budgets, _ = predicted_mp([4, 2, 2])
    r_st_0 = None
    for eta in [mp.mpf("0"), mp.mpf("0.02"), mp.mpf("-0.05"), mp.mpf("0.2"), mp.mpf("0.4")]:
        c_eta = []
        for L, b in zip([4, 2, 2], budgets):
            half = L // 2
            c_eta.extend([(1 + eta) * b / L] * half + [(1 - eta) * b / L] * half)
        diam, r_st = theta_diam_mpmath([4, 2, 2], c_eta)
        in_plateau = abs(diam - pred) < mp.mpf("1e-45")
        print(f"[4,2,2] eta={str(eta):<6} diam={mp.nstr(diam, 14):<18} R_st={mp.nstr(r_st, 12):<16} optimal={in_plateau}")
        if abs(eta) <= mp.mpf("0.2"):
            assert in_plateau
        if eta == 0:
            r_st_0 = r_st
        else:
            assert r_st > r_st_0

    d_unif, _ = theta_diam_mpmath([3, 3, 3], [mp.mpf(1) / 9] * 9)
    assert d_unif == mp.mpf(13)
    c_nonunif = [mp.mpf(7) / 60, mp.mpf(1) / 10, mp.mpf(7) / 60] * 3
    d_nonunif, _ = theta_diam_mpmath([3, 3, 3], c_nonunif)
    assert abs(d_nonunif - mp.mpf(5170) / 399) < mp.mpf("1e-45")
    print(f"Theta(3,3,3) S/2=13.5, uniform={mp.nstr(d_unif, 10)}, non-uniform={mp.nstr(d_nonunif, 12)} PASS")

    # Phase transition scan: fix (L_2, L_3) = (8, 6) (B = 10) for L1 in [10, 12, ..., 22],
    # plus smaller balanced cases [6, 6, 6] and [8, 8, 6]
    scan_list = [[6, 6, 6], [8, 8, 6]] + [[L1, 8, 6] for L1 in range(10, 24, 2)]
    for lengths in scan_list:
        A_cur = mp.mpf(lengths[0])
        B_cur = mp.sqrt(sum(mp.mpf(x) ** 2 for x in lengths[1:]))
        regime, pred_val, _, edge_c = predicted_mp(lengths)
        diam_val, _ = theta_diam_mpmath(lengths, edge_c)
        assert abs(diam_val - pred_val) < mp.mpf("1e-45")
        if A_cur <= B_cur:
            assert abs(pred_val - (A_cur ** 2 + B_cur ** 2) / 2) < mp.mpf("1e-45")
        else:
            assert abs(pred_val - (A_cur + B_cur) ** 2 / 4) < mp.mpf("1e-45")
    print(f"PHASE_TRANSITION_SCAN_PASS ({len(scan_list)} distinct graphs across A/B in [0.71, 2.20])")


if __name__ == "__main__":
    verify_benchmarks()
    verify_exact_rational_identities()
    verify_random_simplex()
    verify_tilt_and_phase_transition()
    print("\nALL_PY_CHECKS_PASS")
