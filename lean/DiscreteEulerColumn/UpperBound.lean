import DiscreteEulerColumn.Compliance

namespace DiscreteEulerColumn

open Finset

noncomputable section

lemma sum_fin_split {N m : ℕ} (hm : m ≤ N) (f : Fin N → ℝ) :
    ∑ i : Fin N, f i =
      (∑ i : Fin m, f ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) +
      (∑ r : Fin (N - m), f ⟨m + r.val, by omega⟩) := by
  have hN : m + (N - m) = N := Nat.add_sub_of_le hm
  let e : Fin m ⊕ Fin (N - m) ≃ Fin N := finSumFinEquiv.trans (finCongr hN)
  rw [← Fintype.sum_equiv e (fun x => f (e x)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  simp only [e, Equiv.trans_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
    finCongr_apply]
  rfl

lemma sum_fin_id_real (m : ℕ) :
    ∑ i : Fin m, ((i.val : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_sq_real (m : ℕ) :
    ∑ i : Fin m, ((i.val : ℝ) + 1) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_tail_center (n : ℕ) :
    ∑ r : Fin n, ((((n : ℝ) + 1) / 2) - ((r.val : ℝ) + 1)) = 0 := by
  have h : ∑ r : Fin n, ((((n : ℝ) + 1) / 2) - ((r.val : ℝ) + 1)) =
      (∑ _r : Fin n, (((n : ℝ) + 1) / 2)) - (∑ r : Fin n, ((r.val : ℝ) + 1)) := by
    rw [Finset.sum_sub_distrib]
  rw [h, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_fin_id_real]
  ring

lemma sum_fin_tail_center_sq (n : ℕ) :
    ∑ r : Fin n, ((((n : ℝ) + 1) / 2) - ((r.val : ℝ) + 1)) ^ 2 =
      (n : ℝ) * ((n : ℝ) ^ 2 - 1) / 12 := by
  have h : ∑ r : Fin n, ((((n : ℝ) + 1) / 2) - ((r.val : ℝ) + 1)) ^ 2 =
      (∑ _r : Fin n, ((((n : ℝ) + 1) / 2) ^ 2)) -
      2 * (((n : ℝ) + 1) / 2) * (∑ r : Fin n, ((r.val : ℝ) + 1)) +
      (∑ r : Fin n, ((r.val : ℝ) + 1) ^ 2) := by
    calc ∑ r : Fin n, ((((n : ℝ) + 1) / 2) - ((r.val : ℝ) + 1)) ^ 2
        = ∑ r : Fin n, ((((n : ℝ) + 1) / 2) ^ 2 -
            2 * (((n : ℝ) + 1) / 2) * ((r.val : ℝ) + 1) + ((r.val : ℝ) + 1) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [h, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, sum_fin_id_real, sum_fin_sq_real]
  ring

theorem testVec_sumZero {N m : ℕ} (hm : m ≤ N - 2) (hN : 3 ≤ N) :
    sumZero (testVec N m) := by
  unfold sumZero
  have hmN : m ≤ N := by omega
  rw [sum_fin_split hmN]
  have h1 : ∑ i : Fin m, testVec N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩ =
      ∑ i : Fin m, ((i.val : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [testVec, i.isLt]
  have h2 : ∑ r : Fin (N - m), testVec N m ⟨m + r.val, by omega⟩ =
      ∑ r : Fin (N - m), (((((N - m : ℕ) : ℝ) + 1) / 2 - ((r.val : ℝ) + 1)) - tParam N m) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnot : ¬ (m + r.val < m) := by omega
    have hsub : m + r.val - m + 1 = r.val + 1 := by omega
    simp [testVec, hnot]
  rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sum_fin_tail_center, sum_fin_id_real]
  have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N - m := by omega
    exact_mod_cast ne_of_gt this
  unfold tParam
  field_simp [hn_ne]
  ring

theorem testVec_norm_sq {N m : ℕ} (hm : m ≤ N - 2) (hN : 3 ≤ N) :
    ∑ i : Fin N, (testVec N m i) ^ 2 = complianceB N m := by
  have hmN : m ≤ N := by omega
  rw [sum_fin_split hmN]
  have h1 : ∑ i : Fin m, (testVec N m ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩) ^ 2 =
      ∑ i : Fin m, ((i.val : ℝ) + 1) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [testVec, i.isLt]
  have h2 : ∑ r : Fin (N - m), (testVec N m ⟨m + r.val, by omega⟩) ^ 2 =
      ∑ r : Fin (N - m),
        (((((N - m : ℕ) : ℝ) + 1) / 2 - ((r.val : ℝ) + 1)) ^ 2 -
          2 * tParam N m * ((((N - m : ℕ) : ℝ) + 1) / 2 - ((r.val : ℝ) + 1)) +
          (tParam N m) ^ 2) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnot : ¬ (m + r.val < m) := by omega
    simp [testVec, hnot]
    ring
  rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      sum_fin_sq_real, sum_fin_tail_center, sum_fin_tail_center_sq]
  have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N - m := by omega
    exact_mod_cast ne_of_gt this
  unfold tParam complianceB
  field_simp [hn_ne]
  ring

theorem testVec_delta_bound {N m : ℕ} (hN : 3 ≤ N) (_hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    ∀ j : Fin N, |thetaDelta (testVec N m) j| ≤ 1 := by
  intro j
  rcases lt_trichotomy j.val m with hlt | heq | hgt
  · -- j < m: increment is 1
    by_cases hj0 : j.val = 0
    · have hm_pos : 0 < m := by omega
      have hdelta : thetaDelta (testVec N m) j = 1 := by
        simp [thetaDelta, hj0, testVec, hm_pos]
      rw [hdelta, abs_one]
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hjm1 : j.val - 1 < m := by omega
      have hdelta : thetaDelta (testVec N m) j = 1 := by
        simp only [thetaDelta, hj_pos, ↓reduceDIte, testVec, hlt, hjm1, ↓reduceIte]
        have hcast : ((j.val - 1 : ℕ) : ℝ) = (j.val : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          norm_num
        rw [hcast]
        ring
      rw [hdelta, abs_one]
  · -- j = m: hinge increment d = (2n^2 - T)/(2n)
    have hn_pos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
    have hnot : ¬ (j.val < m) := by omega
    have hj_sub : j.val - m + 1 = 1 := by omega
    have hd : thetaDelta (testVec N m) j =
        (2 * ((N - m : ℕ) : ℝ) ^ 2 - ((N * (N + 1) : ℕ) : ℝ)) /
          (2 * ((N - m : ℕ) : ℝ)) := by
      by_cases hm0 : m = 0
      · have hj0 : j.val = 0 := by omega
        simp only [thetaDelta, hj0, lt_self_iff_false, ↓reduceDIte, sub_zero, testVec,
          hm0, Nat.sub_zero]
        unfold tParam
        push_cast
        have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
        field_simp [hN_ne]
        ring
      · have hj_pos : 0 < j.val := by omega
        have hjm1 : j.val - 1 < m := by omega
        simp only [thetaDelta, hj_pos, ↓reduceDIte, testVec, hnot, hjm1, ↓reduceIte, hj_sub]
        have hcast1 : ((j.val - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          rw [heq, Nat.cast_sub (by omega)]
          norm_num
        have hm_eq : (m : ℝ) = (N : ℝ) - ((N - m : ℕ) : ℝ) := by
          have : m ≤ N := by omega
          have hsub : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub this
          linarith
        unfold tParam
        rw [hcast1]
        push_cast
        rw [hm_eq]
        have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := ne_of_gt hn_pos
        field_simp [hn_ne]
        ring
    rw [hd, abs_le]
    have hlow : 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) - 1) ≤ ((N * (N + 1) : ℕ) : ℝ) := by
      have h1 : 2 * (N - m) * (N - m - 1) ≤ N * (N + 1) := hsel.1
      have hcast : ((N - m - 1 : ℕ) : ℝ) = ((N - m : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]
        norm_num
      rw [← hcast]
      exact_mod_cast h1
    have hhigh : ((N * (N + 1) : ℕ) : ℝ) ≤ 2 * ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) + 1) := by
      exact_mod_cast hsel.2
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith
  · -- m < j: increment is -1
    have hj_pos : 0 < j.val := by omega
    have hnot1 : ¬ (j.val < m) := by omega
    have hnot2 : ¬ (j.val - 1 < m) := by omega
    have hdelta : thetaDelta (testVec N m) j = -1 := by
      simp only [thetaDelta, hj_pos, ↓reduceDIte, testVec, hnot1, hnot2, ↓reduceIte]
      have hcast : ((j.val - 1 - m + 1 : ℕ) : ℝ) = ((j.val - m + 1 : ℕ) : ℝ) - 1 := by
        have h1 : j.val - 1 - m + 1 = j.val - m := by omega
        have h2 : j.val - m + 1 = (j.val - m) + 1 := rfl
        rw [h1, h2]
        push_cast
        ring
      rw [hcast]
      ring
    rw [hdelta, abs_neg, abs_one]

theorem upper_bound_test_vector {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (hsel : selectorCond N m) :
    sumZero (testVec N m) ∧
    testVec N m ≠ 0 ∧
    ∀ k : Fin N → ℝ, feasibleK k →
      energy k (testVec N m) ≤ (1 / complianceB N m) * ∑ i : Fin N, (testVec N m i) ^ 2 := by
  have hz := testVec_sumZero hm hN
  have hnorm := testVec_norm_sq hm hN
  have hB := complianceB_pos hN hm
  have hne : testVec N m ≠ 0 := by
    intro h0
    have hs : ∑ i : Fin N, (testVec N m i) ^ 2 = 0 := by simp [h0]
    linarith
  refine ⟨hz, hne, fun k hk => ?_⟩
  have hdelta := testVec_delta_bound hN hm hsel
  have he : energy k (testVec N m) ≤ ∑ j : Fin N, k j := by
    unfold energy
    refine Finset.sum_le_sum fun j _ => ?_
    have hsq : (thetaDelta (testVec N m) j) ^ 2 ≤ 1 := by
      have habs := hdelta j
      nlinarith [abs_le.mp habs]
    calc k j * (thetaDelta (testVec N m) j) ^ 2 ≤ k j * 1 :=
          mul_le_mul_of_nonneg_left hsq (hk.1 j)
      _ = k j := mul_one _
  rw [hk.2] at he
  rw [hnorm, one_div, inv_mul_cancel₀ (ne_of_gt hB)]
  exact he

end

end DiscreteEulerColumn
