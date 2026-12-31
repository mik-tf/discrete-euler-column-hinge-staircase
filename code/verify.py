#!/usr/bin/env python3
"""
Exact rational, 40-digit mpmath, and NumPy eigvalsh verification suite for:
  "Exact All-N Rational Hinge-Migration Staircase and Pell Tie Sequence
   in the Optimal Discrete Pinned-Clamped Euler Column"

Pure Python stdlib (fractions.Fraction), mpmath (dps=40), and numpy (NO scipy).
"""

from fractions import Fraction
import math
import numpy as np
import mpmath as mp

mp.mp.dps = 40


def B_frac(N: int, m: int) -> Fraction:
    n = N - m
    return (
        Fraction(m * (m + 1) * (2 * m + 1), 6)
        + Fraction(m * m * (m + 1) * (m + 1), 4 * n)
        + Fraction(n * (n * n - 1), 12)
    )


def t_frac(N: int, m: int) -> Fraction:
    n = N - m
    return Fraction(m * (m + 1), 2 * n)


def selector_ok(N: int, m: int) -> bool:
    T = N * (N + 1)
    n = N - m
    return 2 * n * (n - 1) <= T <= 2 * n * (n + 1)


def opt_k_frac(N: int, m: int) -> list[Fraction]:
    n = N - m
    P = Fraction(1, 1) / B_frac(N, m)
    t = t_frac(N, m)
    k = []
    for j in range(m):
        w = sum((Fraction(i, 1) + t for i in range(j + 1, m + 1)), Fraction(0, 1))
        k.append(P * w)
    k.append(Fraction(0, 1))
    for r in range(1, n):
        k.append(P * Fraction(r * (n - r), 2))
    return k


def test_vec_frac(N: int, m: int) -> list[Fraction]:
    n = N - m
    t = t_frac(N, m)
    v = [Fraction(i, 1) for i in range(1, m + 1)]
    for r in range(1, n + 1):
        v.append(Fraction(n + 1, 2) - Fraction(r, 1) - t)
    return v


def reduced_buckling_matrix(k: np.ndarray) -> np.ndarray:
    """Assemble the (N-1)x(N-1) matrix of Q_k restricted to {sum theta_i = 0}
    in an orthonormal basis Q of the zero-sum hyperplane."""
    N = len(k)
    # Explicit orthonormal Helmert basis of {theta : sum theta_i = 0}
    Q = np.zeros((N, N - 1), dtype=float)
    for j in range(N - 1):
        r = j + 1
        val = 1.0 / math.sqrt(r * (r + 1))
        Q[:r, j] = val
        Q[r, j] = -r * val
    # Difference matrix D: (D theta)_0 = theta_0, (D theta)_j = theta_j - theta_{j-1}
    D = np.zeros((N, N), dtype=float)
    D[0, 0] = 1.0
    for j in range(1, N):
        D[j, j - 1] = -1.0
        D[j, j] = 1.0
    DQ = D @ Q
    return DQ.T @ np.diag(k) @ DQ


def run_verification():
    print("=================================================================")
    print("1. Exact Fraction + mpmath (dps=40) verification for N = 3..250")
    print("=================================================================")
    max_mp_diff_err = mp.mpf(0)
    max_abs_d = Fraction(0, 1)
    expected_small = {
        3: Fraction(1, 2),
        4: Fraction(3, 10),
        5: Fraction(4, 25),
        6: Fraction(5, 56),
        7: Fraction(5, 84),
        8: Fraction(1, 24),
        9: Fraction(7, 240),
        10: Fraction(7, 330),
        11: Fraction(2, 121),
        12: Fraction(1, 78),
    }

    for N in range(3, 251):
        T = N * (N + 1)
        Bs = [B_frac(N, m) for m in range(N - 1)]
        minB = min(Bs)
        min_ms = [m for m in range(N - 1) if Bs[m] == minB]
        sel_ms = [m for m in range(N - 1) if selector_ok(N, m)]
        assert min_ms == sel_ms, f"Selector mismatch at N={N}: {min_ms} vs {sel_ms}"
        assert 1 <= len(min_ms) <= 2, f"Unexpected tie multiplicity at N={N}: {min_ms}"

        # Check exact difference formula for every m = 0..N-3
        for m in range(N - 2):
            n = N - m
            lhs = Bs[m + 1] - Bs[m]
            rhs = Fraction(T * (T - 2 * n * (n - 1)), 4 * n * (n - 1))
            assert lhs == rhs, f"Diff formula failed at N={N}, m={m}"
            # Also verify against 40-digit mpmath
            lhs_mp = mp.mpf(lhs.numerator) / lhs.denominator
            rhs_mp = mp.mpf(T * (T - 2 * n * (n - 1))) / (4 * n * (n - 1))
            max_mp_diff_err = max(max_mp_diff_err, abs(lhs_mp - rhs_mp))

        # Check each minimizing m
        for m in min_ms:
            n = N - m
            tv = test_vec_frac(N, m)
            assert sum(tv, Fraction(0, 1)) == 0
            assert sum((x * x for x in tv), Fraction(0, 1)) == Bs[m]
            for j in range(N):
                inc = tv[0] if j == 0 else tv[j] - tv[j - 1]
                assert abs(inc) <= 1
                if j == m:
                    d_exp = Fraction(2 * n * n - T, 2 * n)
                    assert inc == d_exp
                    max_abs_d = max(max_abs_d, abs(inc))

            k = opt_k_frac(N, m)
            assert all(kj >= 0 for kj in k)
            assert k[m] == 0
            assert sum(k, Fraction(0, 1)) == 1

        if N in expected_small:
            Pstar = Fraction(1, 1) / minB
            assert Pstar == expected_small[N], f"Small N mismatch at {N}: {Pstar}"
            print(f"  N={N:2d}: m*={min_ms}, P*(N)={Pstar} (verified)")

    print(f"  N=3..250: exact Fraction checks PASS, max mpmath diff err = {mp.nstr(max_mp_diff_err, 4)}, max|d| = {max_abs_d}")

    print("\n=================================================================")
    print("2. Spectral multiplicity & unimodal/bimodal check (N = 3..60)")
    print("=================================================================")
    max_eig_err = 0.0
    min_gap_m0 = float("inf")
    min_gap_bimodal = float("inf")

    for N in range(3, 61):
        Bs = [B_frac(N, m) for m in range(N - 1)]
        minB = min(Bs)
        P_exact = float(Fraction(1, 1) / minB)
        min_ms = [m for m in range(N - 1) if Bs[m] == minB]
        for m in min_ms:
            k_np = np.array([float(x) for x in opt_k_frac(N, m)], dtype=float)
            M = reduced_buckling_matrix(k_np)
            evs = np.linalg.eigvalsh(M)
            max_eig_err = max(max_eig_err, abs(evs[0] - P_exact))
            assert abs(evs[0] - P_exact) < 1e-13
            if m == 0:
                # N = 3, m = 0 must be strictly unimodal: [1/2, 3/2]
                assert N == 3
                assert abs(evs[0] - 0.5) < 1e-13 and abs(evs[1] - 1.5) < 1e-13
                min_gap_m0 = min(min_gap_m0, evs[1] - evs[0])
                print(f"  N=3, m*=0 unimodal spectrum: {np.round(evs, 12)}")
            else:
                assert abs(evs[1] - P_exact) < 1e-13
                max_eig_err = max(max_eig_err, abs(evs[1] - P_exact))
                if len(evs) >= 3:
                    gap = (evs[2] - evs[1]) / P_exact
                    min_gap_bimodal = min(min_gap_bimodal, gap)
                    assert gap > 1e-4, f"Unexpected near-triple mode at N={N}, m={m}"

    print(f"  N=3..60: lowest-mode errors < 1e-13, min relative gap (lambda_3 - lambda_2)/P* = {min_gap_bimodal:.6f}")

    print("\n=================================================================")
    print("3. Pell-equation tie sequence & convex mixtures (N = 3, 20, 119, 696, 4059)")
    print("=================================================================")
    pell_pairs = [(3, 0), (20, 5), (119, 34), (696, 203), (4059, 1188)]
    for N_t, m_t in pell_pairs:
        n_low = N_t - m_t - 1
        pell_val = (2 * N_t + 1) ** 2 - 2 * (2 * n_low + 1) ** 2
        assert pell_val == -1
        B1 = B_frac(N_t, m_t)
        B2 = B_frac(N_t, m_t + 1)
        assert B1 == B2 == {3: 2, 20: 350, 119: 69020, 696: 13663988, 4059: 2705391150}[N_t]
        assert selector_ok(N_t, m_t) and selector_ok(N_t, m_t + 1)
        P_tie = Fraction(1, 1) / B1
        print(f"  Pell tie N={N_t:3d}, m={m_t}/{m_t+1}: Pell=-1, B={B1}, P*={P_tie}")

    # Convex mixtures at N = 3 and N = 20
    for N_t, m_t in [(3, 0), (20, 5)]:
        k0 = np.array([float(x) for x in opt_k_frac(N_t, m_t)], dtype=float)
        k1 = np.array([float(x) for x in opt_k_frac(N_t, m_t + 1)], dtype=float)
        P_tie = float(Fraction(1, 1) / B_frac(N_t, m_t))
        for s in [0.0, 0.1, 0.25, 0.5, 0.75, 0.9, 1.0]:
            ks = (1.0 - s) * k0 + s * k1
            evs = np.linalg.eigvalsh(reduced_buckling_matrix(ks))
            assert abs(evs[0] - P_tie) < 1e-13
            if 0.0 < s < 1.0:
                # Strict unimodality inside the open convex segment (no hinge!)
                assert np.all(ks > 0)
                assert evs[1] > P_tie + 1e-6 * P_tie
        print(f"  N={N_t:2d} convex mixture s in [0,1]: lambda_1(s) == P*={P_tie:.10f}, strictly unimodal for s in (0,1)")

    print("\n=================================================================")
    print("4. Random feasible stiffness adversarial checks (0 violations)")
    print("=================================================================")
    rng = np.random.default_rng(20261230)
    max_ratio = 0.0
    total_trials = 0
    for N in [3, 4, 5, 6, 7, 8, 10, 15, 20, 30]:
        Bs = [B_frac(N, m) for m in range(N - 1)]
        P_exact = float(Fraction(1, 1) / min(Bs))
        for _ in range(300):
            # Mix Dirichlet and sparse boundary trials
            if rng.random() < 0.3:
                w = rng.exponential(1.0, size=N)
                mask = rng.random(size=N) < 0.5
                if mask.any():
                    w[mask] = 0.0
                if w.sum() == 0:
                    w[0] = 1.0
            else:
                w = rng.exponential(1.0, size=N)
            k = w / w.sum()
            lam1 = float(np.linalg.eigvalsh(reduced_buckling_matrix(k))[0])
            assert lam1 <= P_exact + 1e-13, f"Feasible k beat P* at N={N}: {lam1} > {P_exact}"
            max_ratio = max(max_ratio, lam1 / P_exact)
            total_trials += 1
    print(f"  {total_trials} random feasible designs across N in [3..30]: 0 violations, max P_1(k)/P*(N) = {max_ratio:.8f}")

    print("\n=================================================================")
    print("5. Continuum limit check (N = 50, 200, 1000, 5000, 20000)")
    print("=================================================================")
    m_lim = 1 - 1 / mp.sqrt(2)
    P_lim = 12 + 9 * mp.sqrt(2)
    for N in [50, 200, 1000, 5000, 20000]:
        # Direct integer selector without O(N) loop
        n_est = int(math.floor(N / math.sqrt(2)))
        m_found = None
        for n_cand in range(max(2, n_est - 3), min(N, n_est + 4)):
            m_cand = N - n_cand
            if selector_ok(N, m_cand):
                m_found = m_cand
        assert m_found is not None
        B_mp = (
            mp.mpf(m_found) * (m_found + 1) * (2 * m_found + 1) / 6
            + mp.mpf(m_found) ** 2 * (m_found + 1) ** 2 / (4 * (N - m_found))
            + mp.mpf(N - m_found) * ((N - m_found) ** 2 - 1) / 12
        )
        rescaled = (mp.mpf(N) ** 3) / B_mp
        assert abs(rescaled - P_lim) < 40 / N
        ratio_m = mp.mpf(m_found) / N
        assert abs(ratio_m - m_lim) <= mp.mpf(2) / N
        print(
            f"  N={N:5d}, m*={m_found:4d}: m*/N={mp.nstr(ratio_m, 10)} (err={mp.nstr(abs(ratio_m - m_lim), 4)}), "
            f"N^3 P*={mp.nstr(rescaled, 11)} (err={mp.nstr(abs(rescaled - P_lim), 4)})"
        )

    print("\nALL PYTHON NUMERICAL & EXACT RATIONAL CHECKS PASS.")


if __name__ == "__main__":
    run_verification()
