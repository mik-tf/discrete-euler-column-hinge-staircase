import DiscreteEulerColumn.LowerBound

namespace DiscreteEulerColumn

open Finset

noncomputable section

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
  obtain ⟨m, hm, hsel⟩ := exists_selector_m hN
  have hmin := selector_minimizes_compliance hN hm hsel
  obtain ⟨hfeas, hhinge⟩ := optK_feasible hN hm
  have hupper := upper_bound_test_vector hN hm hsel
  refine ⟨m, hm, hsel, hmin, hfeas, hhinge, ?_, ?_⟩
  · intro θ hz
    exact stub_and_tail_cauchy_lower_bound hN hm θ hz
  · intro k hk
    exact ⟨testVec N m, hupper.1, hupper.2.1, hupper.2.2 k hk⟩

theorem bimodal_attainment_m_pos {N m : ℕ} (hN : 3 ≤ N) (hm1 : 1 ≤ m) (hm2 : m ≤ N - 2) :
    sumZero (modeU N m) ∧
    sumZero (modeV N m) ∧
    modeU N m ≠ 0 ∧
    modeV N m ≠ 0 ∧
    (∀ a b : ℝ, (∀ i : Fin N, a * modeU N m i + b * modeV N m i = 0) → a = 0 ∧ b = 0) ∧
    energy (optK N m) (modeU N m) = (1 / complianceB N m) * ∑ i : Fin N, (modeU N m i) ^ 2 ∧
    energy (optK N m) (modeV N m) = (1 / complianceB N m) * ∑ i : Fin N, (modeV N m i) ^ 2 := by
  have hmN : m ≤ N := by omega
  have hB := complianceB_pos hN hm2
  have hn_pos : 0 < N - m := by omega
  have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn_pos
  have hzU : sumZero (modeU N m) := by
    unfold sumZero
    rw [sum_fin_split hmN]
    have h1 : ∑ i : Fin m, modeU N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩ =
        ∑ i : Fin m, ((i.val : ℝ) + 1) :=
      Finset.sum_congr rfl fun i _ => by simp [modeU, i.isLt]
    have h2 : ∑ r : Fin (N - m), modeU N m ⟨m + r.val, by omega⟩ =
        ∑ _r : Fin (N - m), (-tParam N m) :=
      Finset.sum_congr rfl fun r _ => by simp [modeU, show ¬ (m + r.val < m) by omega]
    rw [h1, h2, sum_fin_id_real, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    unfold tParam
    field_simp [hn_ne]
    ring
  have hzV : sumZero (modeV N m) := by
    unfold sumZero
    rw [sum_fin_split hmN]
    have h1 : ∑ i : Fin m, modeV N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩ = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [modeV, i.isLt]
    have h2 : ∑ r : Fin (N - m), modeV N m ⟨m + r.val, by omega⟩ =
        ∑ r : Fin (N - m), (((r.val : ℝ) + 1) - (((N - m : ℕ) : ℝ) + 1) / 2) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      have hnot : ¬ (m + r.val < m) := by omega
      simp [modeV, hnot]
    rw [h1, h2, zero_add, Finset.sum_sub_distrib, sum_fin_id_real,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hU_ne : modeU N m ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    simp [modeU, show 0 < m by omega] at hval
  have hV_ne : modeV N m ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨m, by omega⟩
    simp [modeV] at hval
    have hn2 : (2 : ℝ) ≤ (N - m : ℕ) := by exact_mod_cast (by omega : 2 ≤ N - m)
    linarith
  have hlin : ∀ a b : ℝ, (∀ i : Fin N, a * modeU N m i + b * modeV N m i = 0) → a = 0 ∧ b = 0 := by
    intro a b hab
    have h0 := hab ⟨0, by omega⟩
    simp [modeU, modeV, show 0 < m by omega] at h0
    have hm_eq := hab ⟨m, by omega⟩
    simp [modeU, modeV, h0] at hm_eq
    have hn2 : (2 : ℝ) ≤ (N - m : ℕ) := by exact_mod_cast (by omega : 2 ≤ N - m)
    have hne : (1 : ℝ) - (((N - m : ℕ) : ℝ) + 1) / 2 ≠ 0 := by linarith
    exact ⟨h0, hm_eq.resolve_right hne⟩
  have hEU : energy (optK N m) (modeU N m) =
      (1 / complianceB N m) * ∑ i : Fin N, (modeU N m i) ^ 2 := by
    have hnormU : ∑ i : Fin N, (modeU N m i) ^ 2 =
        (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 +
          (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (4 * ((N - m : ℕ) : ℝ)) := by
      rw [sum_fin_split hmN]
      have h1 : ∑ i : Fin m, (modeU N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩) ^ 2 =
          ∑ i : Fin m, ((i.val : ℝ) + 1) ^ 2 :=
        Finset.sum_congr rfl fun i _ => by simp [modeU, i.isLt]
      have h2 : ∑ r : Fin (N - m), (modeU N m ⟨m + r.val, by omega⟩) ^ 2 =
          ∑ _r : Fin (N - m), (-tParam N m) ^ 2 :=
        Finset.sum_congr rfl fun r _ => by simp [modeU, show ¬ (m + r.val < m) by omega]
      rw [h1, h2, sum_fin_sq_real, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      unfold tParam
      field_simp [hn_ne]
      ring
    have heneU : energy (optK N m) (modeU N m) =
        (1 / complianceB N m) * ∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ := by
      unfold energy optK
      rw [sum_fin_split hmN]
      have hs : ∑ j : Fin m, (optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ / complianceB N m) *
            (thetaDelta (modeU N m) ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 =
          (1 / complianceB N m) * ∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hdel : thetaDelta (modeU N m) ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ = 1 := by
          by_cases hj0 : j.val = 0
          · simp [thetaDelta, hj0, modeU, show 0 < m by omega]
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            have hjm1 : j.val - 1 < m := by omega
            simp only [thetaDelta, hjpos, ↓reduceDIte, modeU, j.isLt, hjm1, ↓reduceIte]
            have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; norm_num
            rw [hcast]
            ring
        rw [hdel, one_pow, mul_one]
        ring
      have ht : ∑ r : Fin (N - m), (optWeight N m ⟨m + r.val, by omega⟩ / complianceB N m) *
            (thetaDelta (modeU N m) ⟨m + r.val, by omega⟩) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr0 : r.val = 0
        · have hidx : (⟨m + r.val, by omega⟩ : Fin N) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, optWeight_hinge_zero (by omega), zero_div, zero_mul]
        · have hpos : 0 < m + r.val := by omega
          have hnot1 : ¬ (m + r.val < m) := by omega
          have hnot2 : ¬ (m + r.val - 1 < m) := by omega
          have hdel : thetaDelta (modeU N m) ⟨m + r.val, by omega⟩ = 0 := by
            simp [thetaDelta, hpos, modeU, hnot1, hnot2]
          rw [hdel, zero_pow (by norm_num), mul_zero]
      rw [hs, ht, add_zero]
    rw [heneU, optWeight_stub_sum hmN (by omega : m < N), hnormU]
  have hEV : energy (optK N m) (modeV N m) =
      (1 / complianceB N m) * ∑ i : Fin N, (modeV N m i) ^ 2 := by
    have hnormV : ∑ i : Fin N, (modeV N m i) ^ 2 =
        ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) ^ 2 - 1) / 12 := by
      rw [sum_fin_split hmN]
      have h1 : ∑ i : Fin m, (modeV N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i _ => by simp [modeV, i.isLt]
      have h2 : ∑ r : Fin (N - m), (modeV N m ⟨m + r.val, by omega⟩) ^ 2 =
          ∑ r : Fin (N - m), ((((N - m : ℕ) : ℝ) + 1) / 2 - ((r.val : ℝ) + 1)) ^ 2 := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hnot : ¬ (m + r.val < m) := by omega
        simp [modeV, hnot]
        ring
      rw [h1, h2, zero_add, sum_fin_tail_center_sq]
    have heneV : energy (optK N m) (modeV N m) =
        (1 / complianceB N m) * ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, by omega⟩ := by
      unfold energy optK
      rw [sum_fin_split hmN]
      have hs : ∑ j : Fin m, (optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ / complianceB N m) *
            (thetaDelta (modeV N m) ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hdel : thetaDelta (modeV N m) ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ = 0 := by
          by_cases hj0 : j.val = 0
          · simp [thetaDelta, hj0, modeV, show 0 < m by omega]
          · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
            have hjm1 : j.val - 1 < m := by omega
            simp [thetaDelta, hjpos, modeV, j.isLt, hjm1]
        rw [hdel, zero_pow (by norm_num), mul_zero]
      have ht : ∑ r : Fin (N - m), (optWeight N m ⟨m + r.val, by omega⟩ / complianceB N m) *
            (thetaDelta (modeV N m) ⟨m + r.val, by omega⟩) ^ 2 =
          (1 / complianceB N m) * ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, by omega⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hr0 : r.val = 0
        · have hidx : (⟨m + r.val, by omega⟩ : Fin N) = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hidx, optWeight_hinge_zero (by omega), zero_div, zero_mul, mul_zero]
        · have hpos : 0 < m + r.val := by omega
          have hnot1 : ¬ (m + r.val < m) := by omega
          have hnot2 : ¬ (m + r.val - 1 < m) := by omega
          have hdel : thetaDelta (modeV N m) ⟨m + r.val, by omega⟩ = 1 := by
            simp only [thetaDelta, hpos, ↓reduceDIte, modeV, hnot1, hnot2, ↓reduceIte]
            have hsub1 : m + r.val - m + 1 = r.val + 1 := by omega
            have hsub2 : m + r.val - 1 - m + 1 = r.val := by omega
            rw [hsub1, hsub2]
            push_cast
            ring
          rw [hdel, one_pow, mul_one]
          ring
      rw [hs, ht, zero_add]
    have ht' : ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, by omega⟩ =
        ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ := rfl
    rw [heneV, ht', optWeight_tail_sum hm2, hnormV]
  exact ⟨hzU, hzV, hU_ne, hV_ne, hlin, hEU, hEV⟩

theorem unimodal_N3_m0 :
    ∀ θ : Fin 3 → ℝ, sumZero θ →
      energy (optK 3 0) θ = (1 / complianceB 3 0) * ∑ i : Fin 3, (θ i) ^ 2 →
      ∃ c : ℝ, ∀ i : Fin 3, θ i = c * modeV 3 0 i := by
  intro θ hz heq
  have hsum : θ 0 + θ 1 + θ 2 = 0 := by
    unfold sumZero at hz
    rw [Fin.sum_univ_three] at hz
    linarith
  have hB : complianceB 3 0 = 2 := by
    unfold complianceB
    norm_num
  have hk0 : optK 3 0 0 = 0 := by
    unfold optK optWeight
    norm_num
  have hk1 : optK 3 0 1 = 1 / 2 := by
    unfold optK optWeight complianceB
    norm_num
  have hk2 : optK 3 0 2 = 1 / 2 := by
    unfold optK optWeight complianceB
    norm_num
  have he : energy (optK 3 0) θ = (1 / 2) * (θ 1 - θ 0) ^ 2 + (1 / 2) * (θ 2 - θ 1) ^ 2 := by
    unfold energy
    rw [Fin.sum_univ_three, hk0, hk1, hk2]
    have hd1 : thetaDelta θ 1 = θ 1 - θ 0 := by simp [thetaDelta]
    have hd2 : thetaDelta θ 2 = θ 2 - θ 1 := by simp [thetaDelta]
    rw [hd1, hd2]
    ring
  rw [he, hB] at heq
  rw [Fin.sum_univ_three] at heq
  have hth0' : θ 0 = -(θ 1 + θ 2) := by linarith
  rw [hth0'] at heq
  have hid : (1 / 2 * (θ 1 - -(θ 1 + θ 2)) ^ 2 + 1 / 2 * (θ 2 - θ 1) ^ 2) -
      1 / 2 * ((-(θ 1 + θ 2)) ^ 2 + θ 1 ^ 2 + θ 2 ^ 2) = (3 / 2) * θ 1 ^ 2 := by ring
  have hsq : θ 1 ^ 2 = 0 := by linarith
  have hth1 : θ 1 = 0 := sq_eq_zero_iff.mp hsq
  have hth0 : θ 0 = -θ 2 := by linarith [hth0', hth1]
  refine ⟨θ 2, fun i => ?_⟩
  fin_cases i <;> simp [modeV, hth0, hth1] <;> norm_num

theorem continuum_hinge_ratio_bound {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    |(m : ℝ) / (N : ℝ) - (1 - 1 / Real.sqrt 2)| ≤ 2 / (N : ℝ) := by
  have hn_pos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlow_N : 2 * (N - m) * (N - m - 1) ≤ N * (N + 1) := hsel.1
  have hhigh_N : N * (N + 1) ≤ 2 * (N - m) * (N - m + 1) := hsel.2
  have hnm : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
  have hlow_R : 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) ≤ (N : ℝ) * ((N : ℝ) + 1) := by
    have hcast : ((N - m - 1 : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hcast]
    exact_mod_cast hlow_N
  have hhigh_R : (N : ℝ) * ((N : ℝ) + 1) ≤ 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhigh_N
  have hs2_pos : 0 < Real.sqrt 2 := by positivity
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hub_sq : (2 * ((N - m : ℕ) : ℝ) - 1) ^ 2 < (Real.sqrt 2 * ((N : ℝ) + 1)) ^ 2 := by
    calc (2 * ((N - m : ℕ) : ℝ) - 1) ^ 2
        = 4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) + 1 := by ring
      _ ≤ 2 * (N : ℝ) * ((N : ℝ) + 1) + 1 := by linarith
      _ < 2 * ((N : ℝ) + 1) ^ 2 := by linarith
      _ = (Real.sqrt 2 * ((N : ℝ) + 1)) ^ 2 := by
          rw [mul_pow, hs2_sq]
  have hlb_sq : (Real.sqrt 2 * (N : ℝ)) ^ 2 < (2 * ((N - m : ℕ) : ℝ) + 1) ^ 2 := by
    calc (Real.sqrt 2 * (N : ℝ)) ^ 2 = 2 * (N : ℝ) ^ 2 := by rw [mul_pow, hs2_sq]
      _ < 2 * (N : ℝ) * ((N : ℝ) + 1) + 1 := by linarith
      _ ≤ 4 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) + 1) + 1 := by linarith
      _ = (2 * ((N - m : ℕ) : ℝ) + 1) ^ 2 := by ring
  have hub : 2 * ((N - m : ℕ) : ℝ) - 1 < Real.sqrt 2 * ((N : ℝ) + 1) := by
    nlinarith [mul_pos hs2_pos (by linarith : (0 : ℝ) < (N : ℝ) + 1)]
  have hlb : Real.sqrt 2 * (N : ℝ) < 2 * ((N - m : ℕ) : ℝ) + 1 := by
    nlinarith [hn_pos]
  rw [hnm] at hub hlb
  have hs2_le2 : Real.sqrt 2 ≤ 2 := by nlinarith [hs2_pos, hs2_sq]
  have hinv : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
    field_simp [ne_of_gt hs2_pos]
    linarith [hs2_sq]
  rw [hinv, abs_le]
  constructor
  · rw [← sub_nonneg]
    have hmul : 0 ≤ (N : ℝ) * ((m : ℝ) / (N : ℝ) - (1 - Real.sqrt 2 / 2) - -(2 / (N : ℝ))) := by
      have heq : (N : ℝ) * ((m : ℝ) / (N : ℝ) - (1 - Real.sqrt 2 / 2) - -(2 / (N : ℝ))) =
          (Real.sqrt 2 * (N : ℝ) - 2 * ((N : ℝ) - (m : ℝ)) + 4) / 2 := by
        field_simp [ne_of_gt hN_pos]; ring
      rw [heq]
      linarith
    exact nonneg_of_mul_nonneg_right hmul hN_pos
  · rw [← sub_nonneg]
    have hmul : 0 ≤ (N : ℝ) * (2 / (N : ℝ) - ((m : ℝ) / (N : ℝ) - (1 - Real.sqrt 2 / 2))) := by
      have heq : (N : ℝ) * (2 / (N : ℝ) - ((m : ℝ) / (N : ℝ) - (1 - Real.sqrt 2 / 2))) =
          (2 * ((N : ℝ) - (m : ℝ)) - Real.sqrt 2 * (N : ℝ) + 4) / 2 := by
        field_simp [ne_of_gt hN_pos]; ring
      rw [heq]
      linarith
    exact nonneg_of_mul_nonneg_right hmul hN_pos

end

end DiscreteEulerColumn
