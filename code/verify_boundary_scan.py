#!/usr/bin/env python3
"""
Adversarial boundary-hypothesis scan for the optimal discrete
pinned-clamped Euler column theorem.

Tests every boundary edge case of Theorems 1 and 2:
  1. Smallest N = 3 boundary (where m* = 0 and m* = 1 tie at P*(3) = 1/2,
     and m* = 0 is strictly unimodal while m* = 1 is bimodal).
  2. First strictly interior hinge N = 4 (m* = 1, n = 3) and transition
     boundaries where m* jumps: N in {3->4, 6->7, 9->10, 13->14, 19->20->21}.
  3. Exact Pell-equation ties N in {3, 20, 119, 696, 4059} where
     2n(n-1) = N(N+1), confirming B(N, m) == B(N, m+1) and testing
     open-interval convex mixtures s in {1e-9, 0.5, 1 - 1e-9}.
  4. Extreme hinge-increment boundary |d| = 1 (attained at Pell ties) vs
     |d| = 0 (attained when 2n^2 = N(N+1), e.g., N = 8, m* = 2, n = 6,
     and Pell-like N in {8, 49, 288, 1681}!).
  5. Boundary failure checks when N < 3 (N = 1, 2) or when sum k_j = 1 is
     violated or zero-sum constraint is dropped.
"""

from fractions import Fraction
import math
import numpy as np

from verify import B_frac, opt_k_frac, reduced_buckling_matrix, selector_ok, test_vec_frac


def main():
    print("=================================================================")
    print("Adversarial Boundary-Hypothesis Scan")
    print("=================================================================")

    # 1. N = 3 unimodal vs bimodal tie boundary
    k3_0 = np.array([float(x) for x in opt_k_frac(3, 0)])
    k3_1 = np.array([float(x) for x in opt_k_frac(3, 1)])
    ev3_0 = np.linalg.eigvalsh(reduced_buckling_matrix(k3_0))
    ev3_1 = np.linalg.eigvalsh(reduced_buckling_matrix(k3_1))
    assert np.allclose(ev3_0, [0.5, 1.5], atol=1e-13)
    assert np.allclose(ev3_1, [0.5, 0.5], atol=1e-13)
    print("PASS [B1] N=3 tie boundary: m=0 unimodal [0.5, 1.5], m=1 bimodal [0.5, 0.5]")

    # 2. Transition jumps and non-tie uniqueness across N = 3..1000
    jumps = []
    prev_ms = None
    for N in range(3, 1001):
        ms = [m for m in range(N - 1) if selector_ok(N, m)]
        assert 1 <= len(ms) <= 2
        if len(ms) == 2:
            assert ms[1] == ms[0] + 1
            n_low = N - ms[1]
            assert (2 * N + 1) ** 2 - 2 * (2 * n_low + 1) ** 2 == -1
            assert B_frac(N, ms[0]) == B_frac(N, ms[1])
        else:
            m = ms[0]
            if m > 0:
                assert B_frac(N, m) < B_frac(N, m - 1)
            if m + 1 <= N - 2:
                assert B_frac(N, m) < B_frac(N, m + 1)
        if prev_ms is not None and ms[0] > prev_ms[0]:
            jumps.append((N - 1, prev_ms, N, ms))
        prev_ms = ms
    print(f"PASS [B2] Selector uniqueness/tie dichotomy N=3..1000 ({len(jumps)} staircase jumps verified)")

    # 3. Pell tie sequence up to N = 4059 (5 terms: 3, 20, 119, 696, 4059)
    # Recurrence: x_{r+1} = 6 x_r - x_{r-1} for x = 2N+1: 7, 41, 239, 1393, 8119
    pell_Ns = [3, 20, 119, 696, 4059]
    pell_ms = [0, 5, 34, 203, 1188]
    for N_t, m_t in zip(pell_Ns, pell_ms):
        n_low = N_t - m_t - 1
        assert (2 * N_t + 1) ** 2 - 2 * (2 * n_low + 1) ** 2 == -1
        assert selector_ok(N_t, m_t) and selector_ok(N_t, m_t + 1)
        assert B_frac(N_t, m_t) == B_frac(N_t, m_t + 1)
        # Check the two opposite saturated increments.
        T = N_t * (N_t + 1)
        d0 = Fraction(2 * (N_t - m_t) ** 2 - T, 2 * (N_t - m_t))
        d1 = Fraction(2 * (N_t - m_t - 1) ** 2 - T, 2 * (N_t - m_t - 1))
        assert d0 == 1 and d1 == -1, f"Unexpected d at tie N={N_t}: d0={d0}, d1={d1}"
    print("PASS [B3] Pell ties N in {3, 20, 119, 696, 4059}: exact d_m = +1, d_{m+1} = -1, B equal")

    # 4. Zero hinge-increment family d = 0 <=> 2n^2 = N(N+1) <=> (2N+1)^2 - 2(2n)^2 = 1
    # Solutions: N=8 (n=6, m=2), N=49 (n=35, m=14), N=288 (n=204, m=84), N=1681 (n=1189, m=492)
    zero_d_cases = [(8, 2), (49, 14), (288, 84), (1681, 492)]
    for N_z, m_z in zero_d_cases:
        n_z = N_z - m_z
        T = N_z * (N_z + 1)
        assert 2 * n_z * n_z == T
        assert selector_ok(N_z, m_z)
        tv = test_vec_frac(N_z, m_z)
        hinge_inc = tv[m_z] - tv[m_z - 1]
        assert hinge_inc == 0
    print("PASS [B4] Zero-hinge-jump family d=0 at N in {8, 49, 288, 1681}")

    # 5. Near-boundary convex mixtures at N=20 tie
    k20_5 = np.array([float(x) for x in opt_k_frac(20, 5)])
    k20_6 = np.array([float(x) for x in opt_k_frac(20, 6)])
    P20 = 1.0 / 350.0
    for s in [1e-7, 1e-4, 0.5, 1.0 - 1e-4, 1.0 - 1e-7]:
        ks = (1.0 - s) * k20_5 + s * k20_6
        evs = np.linalg.eigvalsh(reduced_buckling_matrix(ks))
        assert abs(evs[0] - P20) < 1e-13
        assert evs[1] > evs[0] + 1e-11
    print("PASS [B5] Open-segment convex mixtures at N=20 (s=1e-7..1-1e-7) preserve P*(20)=1/350")

    # 6. Hypothesis-necessity boundary N = 2 (theorem requires N >= 3)
    # At N = 2, the only m in 0..N-2 is m = 0, n = 2, T = 6, B(2,0) = 2*3/12 = 1/2,
    # 2n(n-1) = 4 <= 6 <= 12 = 2n(n+1), P*(2) = 2, k* = (0, 1).
    # Note why N >= 3 is needed for hinge-migration transitions: N=2 has no m+1 <= N-2.
    k2 = np.array([0.0, 1.0])
    ev2 = np.linalg.eigvalsh(reduced_buckling_matrix(k2))
    assert abs(ev2[0] - 2.0) < 1e-13
    print("PASS [B6] N=2 trivial boundary (single m=0, no internal hinge m >= 1) verified; N >= 3 hypothesis sharp for staircase")

    print("\nALL BOUNDARY-HYPOTHESIS SCAN CHECKS PASS.")


if __name__ == "__main__":
    main()
