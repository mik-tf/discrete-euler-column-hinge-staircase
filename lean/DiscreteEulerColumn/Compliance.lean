import DiscreteEulerColumn.Defs

namespace DiscreteEulerColumn

noncomputable section

theorem complianceB_pos {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2) :
    0 < complianceB N m := by
  have hn : 2 ≤ N - m := by omega
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hnR : (2 : ℝ) ≤ (N - m : ℕ) := by exact_mod_cast hn
  unfold complianceB
  have h1 : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by positivity
  have h2 : 0 ≤ (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (4 * ((N - m : ℕ) : ℝ)) := by positivity
  have h3 : 0 < ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) ^ 2 - 1) / 12 := by nlinarith
  linarith

theorem compliance_diff_formula {N m : ℕ} (hm : m + 3 ≤ N) :
    complianceB N (m + 1) - complianceB N m =
      ((N * (N + 1) : ℕ) : ℝ) *
        (((N * (N + 1) : ℕ) : ℝ) - 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1)) /
        (4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1)) := by
  have hn_ge3 : 3 ≤ N - m := by omega
  have hnm1 : N - (m + 1) = N - m - 1 := by omega
  have hm_eq : (m : ℝ) = (N : ℝ) - ((N - m : ℕ) : ℝ) := by
    have : m ≤ N := by omega
    have hcast : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub this
    linarith
  have hnm1_cast : ((N - (m + 1) : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - 1 := by
    rw [hnm1, Nat.cast_sub (by omega)]
    norm_num
  have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
    exact ne_of_gt this
  have hn1_ne : ((N - m : ℕ) : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 1 < N - m)
    linarith
  unfold complianceB
  rw [hnm1_cast]
  push_cast
  rw [hm_eq]
  field_simp [hn_ne, hn1_ne]
  ring

theorem pell_tie_iff {N m : ℕ} (hm : m + 3 ≤ N) :
    complianceB N (m + 1) = complianceB N m ↔
      (2 * (N : ℤ) + 1) ^ 2 - 2 * (2 * ((N - m - 1 : ℕ) : ℤ) + 1) ^ 2 = -1 := by
  have hdiff := compliance_diff_formula hm
  have hn_ge3 : 3 ≤ N - m := by omega
  have hn_pos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
  have hn1_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 1 < N - m)
    linarith
  have hT_pos : (0 : ℝ) < ((N * (N + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega : 0 < N) (Nat.succ_pos N)
  have hden_pos : 0 < 4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) := by positivity
  have hiff1 : complianceB N (m + 1) = complianceB N m ↔
      ((N * (N + 1) : ℕ) : ℝ) = 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) := by
    constructor
    · intro heq
      have hz : complianceB N (m + 1) - complianceB N m = 0 := sub_eq_zero.mpr heq
      rw [hdiff] at hz
      have hnum : ((N * (N + 1) : ℕ) : ℝ) *
          (((N * (N + 1) : ℕ) : ℝ) - 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1)) = 0 :=
        (div_eq_zero_iff.mp hz).resolve_right (ne_of_gt hden_pos)
      have hsub : ((N * (N + 1) : ℕ) : ℝ) - 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) = 0 :=
        (mul_eq_zero.mp hnum).resolve_left (ne_of_gt hT_pos)
      linarith
    · intro heq
      apply sub_eq_zero.mp
      rw [hdiff, heq]
      simp
  have hnm1_cast : ((N - m - 1 : ℕ) : ℤ) = ((N - m : ℕ) : ℤ) - 1 := by
    have : 1 ≤ N - m := by omega
    omega
  rw [hiff1]
  constructor
  · intro heq
    have heqZ : ((N * (N + 1) : ℕ) : ℤ) = 2 * ((N - m : ℕ) : ℤ) * (((N - m : ℕ) : ℤ) - 1) := by
      exact_mod_cast heq
    rw [hnm1_cast]
    push_cast at heqZ ⊢
    nlinarith
  · intro hpell
    rw [hnm1_cast] at hpell
    have heqZ : ((N * (N + 1) : ℕ) : ℤ) = 2 * ((N - m : ℕ) : ℤ) * (((N - m : ℕ) : ℤ) - 1) := by
      push_cast
      linarith
    exact_mod_cast heqZ

private lemma step_le_of_le {N m : ℕ} (hm : m + 3 ≤ N)
    (h : N * (N + 1) ≤ 2 * (N - m) * (N - m - 1)) :
    complianceB N (m + 1) ≤ complianceB N m := by
  have hdiff := compliance_diff_formula hm
  have hn_pos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
  have hn1_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 1 < N - m)
    linarith
  have hT_nonneg : (0 : ℝ) ≤ ((N * (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden_pos : 0 < 4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) := by positivity
  have hleR : ((N * (N + 1) : ℕ) : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) := by
    have h1 : N * (N + 1) ≤ 2 * (N - m) * (N - m - 1) := h
    have hcast : ((N - m - 1 : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hcast]
    exact_mod_cast h1
  have hsub : complianceB N (m + 1) - complianceB N m ≤ 0 := by
    rw [hdiff]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hT_nonneg (by linarith)) hden_pos.le
  linarith

private lemma step_ge_of_ge {N m : ℕ} (hm : m + 3 ≤ N)
    (h : 2 * (N - m) * (N - m - 1) ≤ N * (N + 1)) :
    complianceB N m ≤ complianceB N (m + 1) := by
  have hdiff := compliance_diff_formula hm
  have hn_pos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
  have hn1_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) - 1 := by
    have : (1 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 1 < N - m)
    linarith
  have hT_nonneg : (0 : ℝ) ≤ ((N * (N + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hden_pos : 0 < 4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) := by positivity
  have hgeR : 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) ≤ ((N * (N + 1) : ℕ) : ℝ) := by
    have hcast : ((N - m - 1 : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [← hcast]
    exact_mod_cast h
  have hsub : 0 ≤ complianceB N (m + 1) - complianceB N m := by
    rw [hdiff]
    exact div_nonneg (mul_nonneg hT_nonneg (by linarith)) hden_pos.le
  linarith

theorem selector_minimizes_compliance {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    ∀ m', m' ≤ N - 2 → complianceB N m ≤ complianceB N m' := by
  intro m' hm'
  rcases le_or_gt m m' with hle | hlt
  · -- m ≤ m': induct on d = m' - m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    induction d with
    | zero => simp
    | succ d ih =>
      have hm'_prev : m + d ≤ N - 2 := by omega
      have ih_val := ih hm'_prev (by omega)
      have hstep_range : m + d + 3 ≤ N := by omega
      have hn_dec : N - (m + d) ≤ N - m := by omega
      have hn_dec1 : N - (m + d) - 1 ≤ N - m - 1 := by omega
      have h1 : 2 * (N - (m + d)) * (N - (m + d) - 1) ≤ 2 * (N - m) * (N - m - 1) := by
        nlinarith
      have hle_T : 2 * (N - (m + d)) * (N - (m + d) - 1) ≤ N * (N + 1) := le_trans h1 hsel.1
      exact le_trans ih_val (step_ge_of_ge hstep_range hle_T)
  · -- m' < m: induct on d = m - m'
    have hle' : m' ≤ m := Nat.le_of_lt hlt
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle'
    induction d generalizing m' with
    | zero =>
      have : m' = m := by omega
      subst this
      exact le_rfl
    | succ d ih =>
      have hstep_range : m' + 3 ≤ N := by omega
      have ih_val : complianceB N m ≤ complianceB N (m' + 1) := by
        rcases eq_or_lt_of_le (by omega : m' + 1 ≤ m) with heq | hlt1
        · rw [heq]
        · exact ih (m' + 1) (by omega) hlt1 (by omega) (by omega)
      have hn_inc : N - m + 1 ≤ N - m' := by omega
      have hn_inc1 : N - m ≤ N - m' - 1 := by omega
      have h1 : 2 * (N - m) * (N - m + 1) ≤ 2 * (N - m') * (N - m' - 1) := by
        nlinarith
      have hge_T : N * (N + 1) ≤ 2 * (N - m') * (N - m' - 1) := le_trans hsel.2 h1
      exact le_trans ih_val (step_le_of_le hstep_range hge_T)

theorem exists_selector_m {N : ℕ} (hN : 3 ≤ N) :
    ∃ m ≤ N - 2, selectorCond N m := by
  let P : ℕ → Prop := fun m => m ≤ N - 2 ∧ 2 * (N - m) * (N - m - 1) ≤ N * (N + 1)
  have hP : ∃ m, P m := ⟨N - 2, le_rfl, by
    have : N - (N - 2) = 2 := by omega
    rw [this]
    nlinarith⟩
  classical
  let m := Nat.find hP
  have hm_spec : P m := Nat.find_spec hP
  refine ⟨m, hm_spec.1, hm_spec.2, ?_⟩
  by_cases hm0 : m = 0
  · rw [hm0, Nat.sub_zero]
    nlinarith
  · have hm_lt : m - 1 < m := Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos
    have hnot : ¬ P (m - 1) := Nat.find_min hP hm_lt
    have hm1_le : m - 1 ≤ N - 2 := by omega
    have hgt : N * (N + 1) < 2 * (N - (m - 1)) * (N - (m - 1) - 1) := by
      by_contra hle
      exact hnot ⟨hm1_le, Nat.le_of_not_lt hle⟩
    have hsub1 : N - (m - 1) = N - m + 1 := by omega
    rw [hsub1, Nat.add_sub_cancel] at hgt
    nlinarith

theorem small_N_exact_values :
    1 / complianceB 3 0 = 1 / 2 ∧
    1 / complianceB 4 1 = 3 / 10 ∧
    1 / complianceB 5 1 = 4 / 25 ∧
    1 / complianceB 6 1 = 5 / 56 ∧
    1 / complianceB 7 2 = 5 / 84 ∧
    1 / complianceB 8 2 = 1 / 24 ∧
    1 / complianceB 9 2 = 7 / 240 ∧
    1 / complianceB 10 3 = 7 / 330 := by
  unfold complianceB
  norm_num

end

end DiscreteEulerColumn
