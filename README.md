# Exact All-N Rational Hinge-Migration Staircase and Pell Tie Sequence in the Optimal Discrete Pinned-Clamped Euler Column

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822620](https://doi.org/10.5281/zenodo.25822620))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822620.svg)](https://doi.org/10.5281/zenodo.25822620)

We solve the exact optimal buckling-load problem for an `N`-link (`N >= 3`) pinned-clamped discrete rigid-bar Euler column under a linear unit rotational-stiffness budget (`sum_{j=0}^{N-1} k_j = 1`). In contrast to classical continuum and discrete strongest-column models with quadratic-area stiffness scaling `k_j ~ A_j^2`, the linear stiffness budget produces an exact all-`N` rational hinge-migration staircase governed by a pure integer inequality and a negative Pell-equation tie sequence.

## Main results

- **All-`N` rational optimal buckling load and hinge staircase (Theorem 1.1).** For every integer `N >= 3`, `max_{k >= 0, sum k_j = 1} P_1(k) = P_*(N) := 1 / min_{0 <= m <= N-2} B(N, m)`, where `B(N, m)` is an explicit rational compliance function in `m` and `n = N - m`. Minimizing hinge indices `m^*` are characterized by `2n(n - 1) <= N(N + 1) <= 2n(n + 1)` and attained by an explicit rational spring distribution with zero-stiffness hinge `k_{m^*}^* = 0`.
- **Pell-equation ties, unimodal-to-bimodal dichotomy, and continuum limit (Theorem 1.2).** Adjacent hinge indices `m` and `m + 1` tie if and only if `(2N + 1)^2 - 2(2(N - m - 1) + 1)^2 = -1` (`N in {3, 20, 119, 696, ...}`), along which every convex mixture of the two endpoint designs preserves optimality (making the zero-stiffness hinge optional at ties). Buckling is strictly unimodal at `N = 3, m^* = 0` and has exact bimodal multiplicity 2 for every `m^* >= 1`, with continuum asymptotics `lim_{N -> infinity} m^*(N)/N = 1 - 1/sqrt(2)` and `lim_{N -> infinity} N^3 P_*(N) = 12 + 9*sqrt(2)`.

The theorem covers all finite `N >= 3` under the linear rotational-stiffness budget `sum k_j = 1`; nonlinear area-squared stiffness laws (`k_j ~ A_j^2`, `sum A_j = 1`) and post-buckling nonlinear equilibria lie outside the scope of this research paper.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `discrete-euler-column-hinge-staircase.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 project on Mathlib v4.36.0 (`0 sorry` in proof modules, `leanchecker` verified) |
| `code/` | exact rational zero-libm C99 certifier, Python verification, and figure scripts |
| `figures/` | the three paper figures, as PDF and PNG |
| `results/` | archived check outputs, Lean build log, and file checksums |
| `PROVENANCE.md` | how the paper was made and verification boundaries |

## Verification

```
pip install -r code/requirements.txt
make check      # Python exact Fraction, mpmath, NumPy, and boundary-scan checks
make c99        # zero-libm C99 exact rational certifier (-O0 == -O2 == UBSan + selftest)
make figures    # redraws all figures
make pdf        # compiles the paper and intro PDFs
make lean       # needs elan; fetches Mathlib cache and builds the formal proof
```

The Lean 4 project (`lean/`) builds cleanly with zero `sorry`, zero `native_decide`, and standard axioms (`[propext, Classical.choice, Quot.sound]`) checked by `AxiomAudit.lean`, `lake env leanchecker`, and `lean/Challenge.lean`.

## Cite as

Michaël Perreault, *Exact All-N Rational Hinge-Migration Staircase and Pell Tie Sequence in the Optimal Discrete Pinned-Clamped Euler Column*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The accompanying code and Lean project are licensed under the MIT License (`LICENSE`).
