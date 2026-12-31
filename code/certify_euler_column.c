#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Zero-libm exact rational certifier for the optimal discrete pinned-clamped
 * Euler column with linear rotational-stiffness budget (sum k_j = 1).
 *
 * Uses strict ISO C99 checked integer and reduced-fraction arithmetic only
 * (no floating point, no libm, no compiler extensions), so -O0, -O2, and
 * UBSan/ASan produce byte-identical outputs.
 */

typedef struct {
    int64_t num;
    int64_t den; /* strictly positive */
} Rat;

static int64_t iabs64(int64_t x) {
    if (x == INT64_MIN) {
        fprintf(stderr, "FATAL: int64 overflow in iabs64\n");
        exit(2);
    }
    return x < 0 ? -x : x;
}

static int64_t gcd64(int64_t a, int64_t b) {
    a = iabs64(a);
    b = iabs64(b);
    while (b != 0) {
        int64_t r = a % b;
        a = b;
        b = r;
    }
    return a == 0 ? 1 : a;
}

static int64_t mul64_checked(int64_t a, int64_t b) {
    /* Division truncates toward zero. Never evaluate INT64_MIN / -1. */
    if (a > 0 ? (b > INT64_MAX / a || b < INT64_MIN / a)
              : a < 0 && ((b > 0 && a < INT64_MIN / b) ||
                          (b < 0 && a < INT64_MAX / b))) {
        fprintf(stderr, "FATAL: int64 multiplication overflow (%lld * %lld)\n",
                (long long)a, (long long)b);
        exit(2);
    }
    return a * b;
}

static int64_t add64_checked(int64_t a, int64_t b) {
    if ((b > 0 && a > INT64_MAX - b) || (b < 0 && a < INT64_MIN - b)) {
        fprintf(stderr, "FATAL: int64 addition overflow (%lld + %lld)\n",
                (long long)a, (long long)b);
        exit(2);
    }
    return a + b;
}

static int64_t sub64_checked(int64_t a, int64_t b) {
    if ((b < 0 && a > INT64_MAX + b) || (b > 0 && a < INT64_MIN + b)) {
        fprintf(stderr, "FATAL: int64 subtraction overflow (%lld - %lld)\n",
                (long long)a, (long long)b);
        exit(2);
    }
    return a - b;
}

static Rat rat_make(int64_t num, int64_t den) {
    if (den == 0) {
        fprintf(stderr, "FATAL: zero denominator\n");
        exit(2);
    }
    if (den < 0) {
        num = sub64_checked(0, num);
        den = sub64_checked(0, den);
    }
    int64_t g = gcd64(num, den);
    Rat r;
    r.num = num / g;
    r.den = den / g;
    return r;
}

static Rat rat_add(Rat a, Rat b) {
    int64_t g = gcd64(a.den, b.den);
    int64_t ad = a.den / g;
    int64_t bd = b.den / g;
    int64_t lhs = mul64_checked(a.num, bd);
    int64_t rhs = mul64_checked(b.num, ad);
    int64_t num = add64_checked(lhs, rhs);
    int64_t den = mul64_checked(ad, b.den);
    return rat_make(num, den);
}

static Rat rat_sub(Rat a, Rat b) {
    Rat nb = { sub64_checked(0, b.num), b.den };
    return rat_add(a, nb);
}

static Rat rat_mul(Rat a, Rat b) {
    int64_t g1 = gcd64(a.num, b.den);
    int64_t g2 = gcd64(b.num, a.den);
    int64_t n = mul64_checked(a.num / g1, b.num / g2);
    int64_t d = mul64_checked(a.den / g2, b.den / g1);
    return rat_make(n, d);
}

static Rat rat_div(Rat a, Rat b) {
    if (b.num == 0) {
        fprintf(stderr, "FATAL: division by zero rational\n");
        exit(2);
    }
    Rat inv = rat_make(b.den, b.num);
    return rat_mul(a, inv);
}

/* Compare a < b (-1), a == b (0), a > b (1) using 64x64->128 cross-multiplication. */
static int rat_cmp(Rat a, Rat b) {
    if (a.num == b.num && a.den == b.den) return 0;
    if (a.num <= 0 && b.num > 0) return -1;
    if (a.num >= 0 && b.num < 0) return 1;
    if (a.num == 0 && b.num == 0) return 0;

    int neg = (a.num < 0);
    uint64_t an = (uint64_t)(neg ? -a.num : a.num);
    uint64_t bn = (uint64_t)(neg ? -b.num : b.num);
    uint64_t ad = (uint64_t)a.den;
    uint64_t bd = (uint64_t)b.den;

    /* Compute an * bd and bn * ad in 128-bit unsigned (hi, lo) strictly in C99. */
    uint64_t an_lo = an & 0xFFFFFFFFULL, an_hi = an >> 32;
    uint64_t bd_lo = bd & 0xFFFFFFFFULL, bd_hi = bd >> 32;
    uint64_t p0 = an_lo * bd_lo;
    uint64_t p1 = an_lo * bd_hi + an_hi * bd_lo + (p0 >> 32);
    uint64_t lhs_lo = (p1 << 32) | (p0 & 0xFFFFFFFFULL);
    uint64_t lhs_hi = an_hi * bd_hi + (p1 >> 32);

    uint64_t bn_lo = bn & 0xFFFFFFFFULL, bn_hi = bn >> 32;
    uint64_t ad_lo = ad & 0xFFFFFFFFULL, ad_hi = ad >> 32;
    uint64_t q0 = bn_lo * ad_lo;
    uint64_t q1 = bn_lo * ad_hi + bn_hi * ad_lo + (q0 >> 32);
    uint64_t rhs_lo = (q1 << 32) | (q0 & 0xFFFFFFFFULL);
    uint64_t rhs_hi = bn_hi * ad_hi + (q1 >> 32);

    int mag_cmp = 0;
    if (lhs_hi < rhs_hi || (lhs_hi == rhs_hi && lhs_lo < rhs_lo)) mag_cmp = -1;
    else if (lhs_hi > rhs_hi || (lhs_hi == rhs_hi && lhs_lo > rhs_lo)) mag_cmp = 1;
    return neg ? -mag_cmp : mag_cmp;
}

static Rat compliance_B(int64_t N, int64_t m) {
    int64_t n = N - m;
    Rat term1 = rat_make(mul64_checked(mul64_checked(m, m + 1), 2 * m + 1), 6);
    Rat term2 = rat_make(mul64_checked(mul64_checked(m, m), mul64_checked(m + 1, m + 1)),
                         mul64_checked(4, n));
    Rat term3 = rat_make(mul64_checked(n, mul64_checked(n, n) - 1), 12);
    return rat_add(rat_add(term1, term2), term3);
}

typedef struct {
    int sabotage_m_shift;      /* shift selected m by +1 */
    int sabotage_hinge_spring; /* make k[m] nonzero */
    int sabotage_B_num;        /* corrupt B numerator by +1 */
    int sabotage_mode_vec;     /* corrupt modeU[0] by +1 */
} CertConfig;

static int verify_case_N(int64_t N, const CertConfig *cfg, int verbose, Rat *out_Pstar, int64_t *out_m) {
    if (N < 3 || N > 750) return 2;
    int64_t T = mul64_checked(N, N + 1);

    /* 1. Verify B(N, m+1) - B(N, m) == T*(T - 2n(n-1)) / (4n(n-1)) for all m = 0..N-3. */
    for (int64_t m = 0; m <= N - 3; ++m) {
        int64_t n = N - m;
        Rat Bm = compliance_B(N, m);
        if (cfg->sabotage_B_num && m == 0) {
            Bm.num = add64_checked(Bm.num, 1);
        }
        Rat Bm1 = compliance_B(N, m + 1);
        Rat lhs = rat_sub(Bm1, Bm);
        int64_t two_nn1 = mul64_checked(2, mul64_checked(n, n - 1));
        Rat rhs = rat_make(mul64_checked(T, sub64_checked(T, two_nn1)),
                           mul64_checked(2, two_nn1));
        if (rat_cmp(lhs, rhs) != 0) {
            if (verbose) {
                fprintf(stderr, "FAIL[diff] N=%lld m=%lld\n", (long long)N, (long long)m);
            }
            return 1;
        }
    }

    /* 2. Find minimum of B(N, m) over 0..N-2 and verify selector inequality iff. */
    Rat minB = compliance_B(N, 0);
    for (int64_t m = 1; m <= N - 2; ++m) {
        Rat Bm = compliance_B(N, m);
        if (rat_cmp(Bm, minB) < 0) minB = Bm;
    }

    int64_t sel_m = -1;
    for (int64_t m = 0; m <= N - 2; ++m) {
        int64_t n = N - m;
        int is_min = (rat_cmp(compliance_B(N, m), minB) == 0);
        int in_sel = (2 * n * (n - 1) <= T && T <= 2 * n * (n + 1));
        if (is_min != in_sel) {
            if (verbose) {
                fprintf(stderr, "FAIL[selector-iff] N=%lld m=%lld is_min=%d in_sel=%d\n",
                        (long long)N, (long long)m, is_min, in_sel);
            }
            return 1;
        }
        if (in_sel) sel_m = m; /* selects largest optimal m (so bimodal at ties) */
    }
    if (sel_m < 0) return 1;

    if (cfg->sabotage_m_shift) {
        if (sel_m + 1 <= N - 2) sel_m += 1;
        else sel_m -= 1;
    }

    int64_t m = sel_m;
    int64_t n = N - m;
    Rat Bstar = compliance_B(N, m);
    Rat Pstar = rat_div(rat_make(1, 1), Bstar);
    if (out_Pstar) *out_Pstar = Pstar;
    if (out_m) *out_m = m;


    Rat theta[750];
    Rat t = rat_make(mul64_checked(m, m + 1), mul64_checked(2, n));
    for (int64_t i = 0; i < m; ++i) {
        theta[i] = rat_make(i + 1, 1);
    }
    for (int64_t r = 1; r <= n; ++r) {
        Rat half_np1 = rat_make(n + 1, 2);
        theta[m + r - 1] = rat_sub(rat_sub(half_np1, rat_make(r, 1)), t);
    }

    /* 3. Verify zero-sum, norm squared == Bstar, |Delta| <= 1, and exact hinge increment. */
    Rat sum_th = rat_make(0, 1);
    Rat norm_sq = rat_make(0, 1);
    for (int64_t i = 0; i < N; ++i) {
        sum_th = rat_add(sum_th, theta[i]);
        norm_sq = rat_add(norm_sq, rat_mul(theta[i], theta[i]));
    }
    if (sum_th.num != 0 || rat_cmp(norm_sq, Bstar) != 0) {
        if (verbose) fprintf(stderr, "FAIL[testvec-norm] N=%lld m=%lld\n", (long long)N, (long long)m);
        return 1;
    }

    Rat one = rat_make(1, 1);
    Rat neg_one = rat_make(-1, 1);
    Rat d_expect = rat_make(sub64_checked(mul64_checked(2, mul64_checked(n, n)), T),
                            mul64_checked(2, n));
    for (int64_t j = 0; j < N; ++j) {
        Rat delta = (j == 0) ? theta[0] : rat_sub(theta[j], theta[j - 1]);
        if (rat_cmp(delta, one) > 0 || rat_cmp(delta, neg_one) < 0) {
            if (verbose) fprintf(stderr, "FAIL[delta-bound] N=%lld m=%lld j=%lld\n",
                                 (long long)N, (long long)m, (long long)j);
            return 1;
        }
        if (j == m && rat_cmp(delta, d_expect) != 0) {
            if (verbose) fprintf(stderr, "FAIL[hinge-inc] N=%lld m=%lld\n", (long long)N, (long long)m);
            return 1;
        }
    }

    /* 4. Construct optimal springs k* and check feasibility + sum == 1 + hinge == 0. */
    Rat kstar[750];
    Rat sum_k = rat_make(0, 1);
    for (int64_t j = 0; j < N; ++j) {
        Rat w = rat_make(0, 1);
        if (j < m) {
            for (int64_t i = j + 1; i <= m; ++i) {
                w = rat_add(w, rat_add(rat_make(i, 1), t));
            }
        } else if (j == m) {
            w = rat_make(cfg->sabotage_hinge_spring ? 1 : 0, 1);
        } else {
            int64_t r = j - m;
            w = rat_make(mul64_checked(r, n - r), 2);
        }
        kstar[j] = rat_mul(Pstar, w);
        if (kstar[j].num < 0) {
            if (verbose) fprintf(stderr, "FAIL[k-nonneg] N=%lld j=%lld\n", (long long)N, (long long)j);
            return 1;
        }
        sum_k = rat_add(sum_k, kstar[j]);
    }
    if (kstar[m].num != 0 || rat_cmp(sum_k, one) != 0) {
        if (verbose) fprintf(stderr, "FAIL[k-sum-hinge] N=%lld m=%lld\n", (long long)N, (long long)m);
        return 1;
    }

    /* 5. Check exact KKT/Euler-Lagrange eigenmode equations (D^T K* D mode)_i - P* mode_i = const. */
    if (m >= 1 && N <= 60) {
        Rat modeU[64], modeV[64];
        for (int64_t i = 0; i < N; ++i) {
            if (i < m) {
                modeU[i] = rat_make(i + 1, 1);
                modeV[i] = rat_make(0, 1);
            } else {
                int64_t r = i - m + 1;
                modeU[i] = rat_make(-t.num, t.den);
                modeV[i] = rat_sub(rat_make(r, 1), rat_make(n + 1, 2));
            }
        }
        if (cfg->sabotage_mode_vec) {
            modeU[0] = rat_add(modeU[0], one);
        }

        const Rat *modes[2] = { modeU, modeV };
        for (int mid = 0; mid < 2; ++mid) {
            const Rat *v = modes[mid];
            Rat s = rat_make(0, 1);
            for (int64_t i = 0; i < N; ++i) s = rat_add(s, v[i]);
            if (s.num != 0) {
                if (verbose) fprintf(stderr, "FAIL[mode-sum] N=%lld mid=%d\n", (long long)N, mid);
                return 1;
            }
            Rat dvec[64];
            for (int64_t j = 0; j < N; ++j) {
                Rat dv = (j == 0) ? v[0] : rat_sub(v[j], v[j - 1]);
                dvec[j] = rat_mul(kstar[j], dv);
            }
            Rat mu0 = rat_make(0, 1);
            for (int64_t i = 0; i < N; ++i) {
                Rat action = (i + 1 < N) ? rat_sub(dvec[i], dvec[i + 1]) : dvec[i];
                Rat resid = rat_sub(action, rat_mul(Pstar, v[i]));
                if (i == 0) mu0 = resid;
                else if (rat_cmp(resid, mu0) != 0) {
                    if (verbose) fprintf(stderr, "FAIL[mode-kkt] N=%lld mid=%d i=%lld\n",
                                         (long long)N, mid, (long long)i);
                    return 1;
                }
            }
        }
    }

    return 0;
}

static int run_all_checks(const CertConfig *cfg, int verbose) {
    /* Verify N = 3..50 */
    for (int64_t N = 3; N <= 50; ++N) {
        Rat Pstar;
        int64_t mstar = 0;
        if (verify_case_N(N, cfg, verbose, &Pstar, &mstar) != 0) return 1;
        if (verbose && N <= 10) {
            printf("N=%2lld m*=%lld P*=%lld/%lld\n",
                   (long long)N, (long long)mstar, (long long)Pstar.num, (long long)Pstar.den);
        }
    }

    /* Verify exact Pell ties at N = 3, 20, 119, 696 */
    const int64_t pell_N[4] = { 3, 20, 119, 696 };
    const int64_t pell_m[4] = { 0, 5, 34, 203 };
    for (int idx = 0; idx < 4; ++idx) {
        int64_t N = pell_N[idx];
        int64_t m = pell_m[idx];
        int64_t n_low = N - m - 1;
        int64_t lhs = mul64_checked(2 * N + 1, 2 * N + 1) -
                      mul64_checked(2, mul64_checked(2 * n_low + 1, 2 * n_low + 1));
        Rat B1 = compliance_B(N, m);
        Rat B2 = compliance_B(N, m + 1);
        if (cfg->sabotage_B_num && idx == 0) B1.num = add64_checked(B1.num, 1);
        if (lhs != -1 || rat_cmp(B1, B2) != 0) {
            if (verbose) fprintf(stderr, "FAIL[pell] N=%lld m=%lld\n", (long long)N, (long long)m);
            return 1;
        }
        if (verbose) {
            printf("Pell tie N=%3lld m=%3lld/%3lld: (2N+1)^2 - 2(2n_low+1)^2 = %lld, B = %lld/%lld, P* = %lld/%lld\n",
                   (long long)N, (long long)m, (long long)(m + 1), (long long)lhs,
                   (long long)B1.num, (long long)B1.den,
                   (long long)B1.den, (long long)B1.num);
        }
    }
    return 0;
}

static int run_selftest(void) {
    CertConfig clean = {0, 0, 0, 0};
    if (run_all_checks(&clean, 0) != 0) {
        fprintf(stderr, "SELFTEST FAIL: clean control failed\n");
        return 1;
    }

    const CertConfig mutants[] = {
        {1, 0, 0, 0}, {0, 1, 0, 0}, {0, 0, 1, 0}, {0, 0, 0, 1}
    };
    for (size_t i = 0; i < sizeof mutants / sizeof mutants[0]; ++i) {
        if (run_all_checks(&mutants[i], 0) == 0) return 1;
    }

    printf("SELFTEST PASS: 1 clean control passed, 4/4 sabotaged mutants rejected.\n");
    return 0;
}

int main(int argc, char **argv) {
    int selftest = 0;
    for (int i = 1; i < argc; ++i) {
        if (strcmp(argv[i], "--selftest") == 0) selftest = 1;
    }
    CertConfig clean = {0, 0, 0, 0};
    if (run_all_checks(&clean, 1) != 0) return 1;
    if (selftest && run_selftest() != 0) return 1;
    printf("ALL C99 EXACT RATIONAL CHECKS PASS (N=3..50, Pell N in {3,20,119,696}).\n");
    return 0;
}
