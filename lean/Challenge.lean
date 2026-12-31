import Mathlib

namespace DiscreteEulerColumn

open Finset

noncomputable section

def tParam (N m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) / (2 * ((N - m : ℕ) : ℝ))

def complianceB (N m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 +
    (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (4 * ((N - m : ℕ) : ℝ)) +
    ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) ^ 2 - 1) / 12

def selectorCond (N m : ℕ) : Prop :=
  2 * (N - m) * (N - m - 1) ≤ N * (N + 1) ∧ N * (N + 1) ≤ 2 * (N - m) * (N - m + 1)

def sumZero {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∑ i : Fin N, θ i = 0

def thetaDelta {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  θ j - if _h : 0 < j.val then θ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0

def energy {N : ℕ} (k θ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, k j * (thetaDelta θ j) ^ 2

def feasibleK {N : ℕ} (k : Fin N → ℝ) : Prop :=
  (∀ j : Fin N, 0 ≤ k j) ∧ ∑ j : Fin N, k j = 1

def testVec (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then ((i.val : ℝ) + 1)
  else (((N - m : ℕ) : ℝ) + 1) / 2 - ((i.val - m + 1 : ℕ) : ℝ) - tParam N m

def optWeight (N m : ℕ) (j : Fin N) : ℝ :=
  if j.val < m then
    ∑ i ∈ Finset.Ico (j.val + 1) (m + 1), ((i : ℝ) + tParam N m)
  else if j.val = m then 0
  else ((j.val - m : ℕ) : ℝ) * ((N - j.val : ℕ) : ℝ) / 2

def optK (N m : ℕ) (j : Fin N) : ℝ :=
  optWeight N m j / complianceB N m

def modeU (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then ((i.val : ℝ) + 1) else -tParam N m

def modeV (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then 0 else ((i.val - m + 1 : ℕ) : ℝ) - (((N - m : ℕ) : ℝ) + 1) / 2

theorem compliance_diff_formula {N m : ℕ} (hm : m + 3 ≤ N) :
    complianceB N (m + 1) - complianceB N m =
      ((N * (N + 1) : ℕ) : ℝ) *
        (((N * (N + 1) : ℕ) : ℝ) - 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1)) /
        (4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1)) := by
  sorry

theorem pell_tie_iff {N m : ℕ} (hm : m + 3 ≤ N) :
    complianceB N (m + 1) = complianceB N m ↔
      (2 * (N : ℤ) + 1) ^ 2 - 2 * (2 * ((N - m - 1 : ℕ) : ℤ) + 1) ^ 2 = -1 := by
  sorry

theorem selector_minimizes_compliance {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    ∀ m', m' ≤ N - 2 → complianceB N m ≤ complianceB N m' := by
  sorry

theorem exists_selector_m {N : ℕ} (hN : 3 ≤ N) :
    ∃ m ≤ N - 2, selectorCond N m := by
  sorry

theorem small_N_exact_values :
    1 / complianceB 3 0 = 1 / 2 ∧
    1 / complianceB 4 1 = 3 / 10 ∧
    1 / complianceB 5 1 = 4 / 25 ∧
    1 / complianceB 6 1 = 5 / 56 ∧
    1 / complianceB 7 2 = 5 / 84 ∧
    1 / complianceB 8 2 = 1 / 24 ∧
    1 / complianceB 9 2 = 7 / 240 ∧
    1 / complianceB 10 3 = 7 / 330 := by
  sorry

theorem upper_bound_test_vector {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    sumZero (testVec N m) ∧
    testVec N m ≠ 0 ∧
    ∀ k : Fin N → ℝ, feasibleK k →
      energy k (testVec N m) ≤ (1 / complianceB N m) * ∑ i : Fin N, (testVec N m i) ^ 2 := by
  sorry

theorem optK_feasible {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2) :
    feasibleK (optK N m) ∧ optK N m ⟨m, by omega⟩ = 0 := by
  sorry

theorem stub_and_tail_cauchy_lower_bound {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (θ : Fin N → ℝ) (hzero : sumZero θ) :
    (1 / complianceB N m) * ∑ i : Fin N, (θ i) ^ 2 ≤ energy (optK N m) θ := by
  sorry

theorem global_optimality_all_N {N : ℕ} (hN : 3 ≤ N) :
    ∃ m, ∃ (hm : m ≤ N - 2),
      selectorCond N m ∧
      (∀ m', m' ≤ N - 2 → complianceB N m ≤ complianceB N m') ∧
      feasibleK (optK N m) ∧
      optK N m ⟨m, Nat.lt_of_le_of_lt hm (by omega)⟩ = 0 ∧
      (∀ θ : Fin N → ℝ, sumZero θ →
        (1 / complianceB N m) * ∑ i : Fin N, (θ i) ^ 2 ≤ energy (optK N m) θ) ∧
      (∀ k : Fin N → ℝ, feasibleK k →
        ∃ θ : Fin N → ℝ, sumZero θ ∧ θ ≠ 0 ∧
          energy k θ ≤ (1 / complianceB N m) * ∑ i : Fin N, (θ i) ^ 2) := by
  sorry

theorem bimodal_attainment_m_pos {N m : ℕ} (hN : 3 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N - 2) :
    sumZero (modeU N m) ∧
    sumZero (modeV N m) ∧
    modeU N m ≠ 0 ∧
    modeV N m ≠ 0 ∧
    (∀ a b : ℝ, (∀ i : Fin N, a * modeU N m i + b * modeV N m i = 0) → a = 0 ∧ b = 0) ∧
    energy (optK N m) (modeU N m) = (1 / complianceB N m) * ∑ i : Fin N, (modeU N m i) ^ 2 ∧
    energy (optK N m) (modeV N m) = (1 / complianceB N m) * ∑ i : Fin N, (modeV N m i) ^ 2 := by
  sorry

theorem unimodal_N3_m0 :
    ∀ θ : Fin 3 → ℝ, sumZero θ →
      energy (optK 3 0) θ = (1 / complianceB 3 0) * ∑ i : Fin 3, (θ i) ^ 2 →
      ∃ c : ℝ, ∀ i : Fin 3, θ i = c * modeV 3 0 i := by
  sorry

theorem continuum_hinge_ratio_bound {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    |(m : ℝ) / (N : ℝ) - (1 - 1 / Real.sqrt 2)| ≤ 2 / (N : ℝ) := by
  sorry

end

end DiscreteEulerColumn
