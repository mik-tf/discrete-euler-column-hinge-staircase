import Mathlib

namespace DiscreteEulerColumn

open Finset

noncomputable section

/-- Non-dimensional coupling parameter `t = m(m+1)/(2(N-m))`. -/
def tParam (N m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) / (2 * ((N - m : ℕ) : ℝ))

/-- Exact rational compliance `B(N, m)` for hinge index `m` (`0 ≤ m ≤ N - 2`). -/
def complianceB (N m : ℕ) : ℝ :=
  (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 +
    (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (4 * ((N - m : ℕ) : ℝ)) +
    ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) ^ 2 - 1) / 12

/-- Pure integer inequality characterizing optimal hinge indices `m`. -/
def selectorCond (N m : ℕ) : Prop :=
  2 * (N - m) * (N - m - 1) ≤ N * (N + 1) ∧ N * (N + 1) ≤ 2 * (N - m) * (N - m + 1)

/-- Top-pin horizontal zero-sum constraint on bar angles `θ : Fin N → ℝ`. -/
def sumZero {N : ℕ} (θ : Fin N → ℝ) : Prop :=
  ∑ i : Fin N, θ i = 0

/-- Relative angle increment across joint `j`, with clamped base reference `θ_0 = 0`. -/
def thetaDelta {N : ℕ} (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  θ j - if _h : 0 < j.val then θ ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩ else 0

/-- Bending potential energy `Q_k(θ) = k_0 θ_1^2 + ∑_{j=1}^{N-1} k_j (θ_{j+1} - θ_j)^2`. -/
def energy {N : ℕ} (k θ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, k j * (thetaDelta θ j) ^ 2

/-- Feasible stiffness distribution: nonnegative springs summing to `1`. -/
def feasibleK {N : ℕ} (k : Fin N → ℝ) : Prop :=
  (∀ j : Fin N, 0 ≤ k j) ∧ ∑ j : Fin N, k j = 1

/-- Unnormalized zero-sum rational test vector `x_i = i`, `y_r = (n+1)/2 - r - t`. -/
def testVec (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then ((i.val : ℝ) + 1)
  else (((N - m : ℕ) : ℝ) + 1) / 2 - ((i.val - m + 1 : ℕ) : ℝ) - tParam N m

/-- Unnormalized optimal spring weights `w_j = k_j^* / P_*(N)`. -/
def optWeight (N m : ℕ) (j : Fin N) : ℝ :=
  if j.val < m then
    ∑ i ∈ Finset.Ico (j.val + 1) (m + 1), ((i : ℝ) + tParam N m)
  else if j.val = m then 0
  else ((j.val - m : ℕ) : ℝ) * ((N - j.val : ℕ) : ℝ) / 2

/-- Normalized optimal spring stiffness distribution `k^*` for hinge index `m`. -/
def optK (N m : ℕ) (j : Fin N) : ℝ :=
  optWeight N m j / complianceB N m

/-- Stub buckling mode (nonzero when `m ≥ 1`). -/
def modeU (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then ((i.val : ℝ) + 1) else -tParam N m

/-- Tail buckling mode (affine on the tail, zero on the stub). -/
def modeV (N m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m then 0 else ((i.val - m + 1 : ℕ) : ℝ) - (((N - m : ℕ) : ℝ) + 1) / 2

end

end DiscreteEulerColumn
