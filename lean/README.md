# Lean 4 Formalization: Optimal Discrete Pinned-Clamped Euler Column

This directory contains a standalone Lean 4 (Mathlib v4.36.0) formalization of the exact all-`N` rational hinge-migration staircase, Pell-equation tie condition, global optimality, unimodal-to-bimodal mode attainment, and continuum hinge-location bound for the optimal discrete pinned-clamped Euler column under a linear rotational-stiffness budget.

## Files

- `DiscreteEulerColumn/Defs.lean`: Core definitions (`tParam`, `complianceB`, `selectorCond`, `sumZero`, `thetaDelta`, `energy`, `feasibleK`, `testVec`, `optWeight`, `optK`, `modeU`, `modeV`).
- `DiscreteEulerColumn/Compliance.lean`: Exact discrete difference formula `compliance_diff_formula`, Pell tie equivalence `pell_tie_iff`, selector existence `exists_selector_m`, global compliance minimization `selector_minimizes_compliance`, and exact `N = 3..10` values `small_N_exact_values`.
- `DiscreteEulerColumn/UpperBound.lean`: Zero-sum test vector properties (`testVec_sumZero`, `testVec_norm_sq`, `testVec_delta_bound`) and universal Rayleigh upper bound `upper_bound_test_vector`.
- `DiscreteEulerColumn/LowerBound.lean`: Optimal design feasibility (`optK_feasible`) and finite-sum Cauchy-Schwarz / Lagrange identity lower bound (`stub_and_tail_cauchy_lower_bound`).
- `DiscreteEulerColumn/Main.lean`: Global all-`N >= 3` optimality (`global_optimality_all_N`), bimodal eigenmode attainment (`bimodal_attainment_m_pos`), `N = 3, m = 0` unimodality (`unimodal_N3_m0`), and continuum hinge-ratio bound (`continuum_hinge_ratio_bound`).
- `Challenge.lean`: Statement-only template with twelve placeholders, excluded from the library and verified against the compiled library via `lean-challenge-check`.
- `AxiomAudit.lean`: `#print axioms` verification across all public theorems.

## Verification

```bash
cd lean
lake exe cache get
lake build
lake env lean AxiomAudit.lean
for m in Defs Compliance UpperBound LowerBound Main; do
  lake env leanchecker DiscreteEulerColumn.$m
done
```
