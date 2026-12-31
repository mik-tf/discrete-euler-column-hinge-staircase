import DiscreteEulerColumn

/-!
# Axiom Audit for DiscreteEulerColumn

Verifies that every public theorem uses only the standard Lean 4 axioms
`[propext, Classical.choice, Quot.sound]`, with zero `sorryAx`,
zero `Lean.ofReduceBool` (`native_decide`), and zero custom axioms.
-/

#print axioms DiscreteEulerColumn.complianceB_pos
#print axioms DiscreteEulerColumn.compliance_diff_formula
#print axioms DiscreteEulerColumn.pell_tie_iff
#print axioms DiscreteEulerColumn.selector_minimizes_compliance
#print axioms DiscreteEulerColumn.exists_selector_m
#print axioms DiscreteEulerColumn.small_N_exact_values
#print axioms DiscreteEulerColumn.testVec_sumZero
#print axioms DiscreteEulerColumn.testVec_norm_sq
#print axioms DiscreteEulerColumn.testVec_delta_bound
#print axioms DiscreteEulerColumn.upper_bound_test_vector
#print axioms DiscreteEulerColumn.optK_feasible
#print axioms DiscreteEulerColumn.stub_and_tail_cauchy_lower_bound
#print axioms DiscreteEulerColumn.global_optimality_all_N
#print axioms DiscreteEulerColumn.bimodal_attainment_m_pos
#print axioms DiscreteEulerColumn.unimodal_N3_m0
#print axioms DiscreteEulerColumn.continuum_hinge_ratio_bound
