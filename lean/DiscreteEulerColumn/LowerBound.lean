import DiscreteEulerColumn.UpperBound

namespace DiscreteEulerColumn

open Finset

noncomputable section

lemma add_lt_of_lt_sub_left {m r N : ℕ} (h : r < N - m) : m + r < N := by omega

private lemma fin_congr_app {N : ℕ} (f : Fin N → ℝ) {a b : ℕ} (ha : a < N) (hb : b < N)
    (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h
  rfl

private lemma card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.filter (fun r : Fin n => r.val < k) Finset.univ).card = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.filter (fun r : Fin n => r.val < k + 1) Finset.univ =
        insert ⟨k, hk⟩ (Finset.filter (fun r : Fin n => r.val < k) Finset.univ) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : ⟨k, hk⟩ ∉ Finset.filter (fun r : Fin n => r.val < k) Finset.univ := by simp
    rw [hset, Finset.card_insert_of_notMem hnot, ih (by omega)]

private lemma card_fin_Ico_lt (n a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    (Finset.filter (fun r : Fin n => a ≤ r.val ∧ r.val < b) Finset.univ).card = b - a := by
  have h1 : Finset.filter (fun r : Fin n => r.val < b) Finset.univ =
      Finset.filter (fun r : Fin n => r.val < a) Finset.univ ∪
      Finset.filter (fun r : Fin n => a ≤ r.val ∧ r.val < b) Finset.univ := by
    ext r
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hdisj : Disjoint
      (Finset.filter (fun r : Fin n => r.val < a) Finset.univ)
      (Finset.filter (fun r : Fin n => a ≤ r.val ∧ r.val < b) Finset.univ) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
    omega
  have hc := congrArg Finset.card h1
  rw [Finset.card_union_of_disjoint hdisj, card_fin_lt n b hb, card_fin_lt n a (le_trans hab hb)] at hc
  omega

private lemma sum_fin_Ico_eq_sum_ite {m j : ℕ} (_hj : j < m) (c : ℝ) :
    ∑ i ∈ Finset.Ico (j + 1) (m + 1), ((i : ℝ) + c) =
      ∑ i : Fin m, if j ≤ i.val then ((i.val : ℝ) + 1 + c) else 0 := by
  have h1 : Finset.Ico (j + 1) (m + 1) = (Finset.Ico j m).image (· + 1) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [h1, Finset.sum_image (fun a ha b hb hab => by
    have ha' := Finset.mem_Ico.mp ha
    have hb' := Finset.mem_Ico.mp hb
    omega)]
  have h2 : ∑ y ∈ Finset.Ico j m, (((y + 1 : ℕ) : ℝ) + c) =
      ∑ y ∈ Finset.range m, if j ≤ y then ((y : ℝ) + 1 + c) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun y _ => by push_cast; ring)
    ext y
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [h2, ← Fin.sum_univ_eq_sum_range (fun y => if j ≤ y then ((y : ℝ) + 1 + c) else 0)]

lemma sum_fin_range_id_zero (n : ℕ) :
    ∑ r : Fin n, (r.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma sum_fin_range_sq_zero (n : ℕ) :
    ∑ r : Fin n, (r.val : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

lemma optWeight_nonneg {N m : ℕ} (j : Fin N) : 0 ≤ optWeight N m j := by
  unfold optWeight
  split_ifs
  · refine Finset.sum_nonneg fun i _ => ?_
    have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have ht : 0 ≤ tParam N m := by unfold tParam; positivity
    linarith
  · exact le_rfl
  · positivity

lemma optWeight_hinge_zero {N m : ℕ} (hm : m < N) :
    optWeight N m ⟨m, hm⟩ = 0 := by
  simp [optWeight]

lemma optWeight_stub_sum {N m : ℕ} (hmN : m ≤ N) (hmn : m < N) :
    ∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 +
        (m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 / (4 * ((N - m : ℕ) : ℝ)) := by
  have hrewrite : ∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ =
      ∑ j : Fin m, ∑ i : Fin m,
        if j.val ≤ i.val then ((i.val : ℝ) + 1 + tParam N m) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [optWeight, j.isLt, ↓reduceIte]
    exact sum_fin_Ico_eq_sum_ite j.isLt (tParam N m)
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      (∑ j : Fin m, if j.val ≤ i.val then ((i.val : ℝ) + 1 + tParam N m) else 0) =
        ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1 + tParam N m) := by
    intro i
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.filter (fun j : Fin m => j.val ≤ i.val) Finset.univ).card = i.val + 1 := by
      have hset : Finset.filter (fun j : Fin m => j.val ≤ i.val) Finset.univ =
          Finset.filter (fun j : Fin m => j.val < i.val + 1) Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hset, card_fin_lt m (i.val + 1) i.isLt]
    rw [hcard]
    push_cast
    ring
  simp_rw [hinner]
  have hsplit : ∑ i : Fin m, ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1 + tParam N m) =
      (∑ i : Fin m, ((i.val : ℝ) + 1) ^ 2) +
        tParam N m * (∑ i : Fin m, ((i.val : ℝ) + 1)) := by
    calc ∑ i : Fin m, ((i.val : ℝ) + 1) * ((i.val : ℝ) + 1 + tParam N m)
        = ∑ i : Fin m, (((i.val : ℝ) + 1) ^ 2 + tParam N m * ((i.val : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_fin_sq_real, sum_fin_id_real]
  have hn_ne : ((N - m : ℕ) : ℝ) ≠ 0 := by
    have : 0 < N - m := by omega
    exact_mod_cast ne_of_gt this
  unfold tParam
  field_simp [hn_ne]
  ring

lemma optWeight_tail_sum {N m : ℕ} (_hm : m ≤ N - 2) :
    ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ =
      ((N - m : ℕ) : ℝ) * (((N - m : ℕ) : ℝ) ^ 2 - 1) / 12 := by
  have hrewrite : ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ =
      ∑ r : Fin (N - m),
        (((N - m : ℕ) : ℝ) * (r.val : ℝ) - (r.val : ℝ) ^ 2) / 2 := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr0 : r.val = 0
    · simp [optWeight, hr0]
    · have hnot1 : ¬ (m + r.val < m) := by omega
      have hnot2 : ¬ (m + r.val = m) := by omega
      simp only [optWeight, hnot1, hnot2, ↓reduceIte]
      have hsub1 : m + r.val - m = r.val := by omega
      have hsub2 : N - (m + r.val) = N - m - r.val := by omega
      rw [hsub1, hsub2]
      have hr_le : r.val ≤ N - m := by omega
      rw [Nat.cast_sub hr_le]
      ring
  rw [hrewrite]
  have hsplit : ∑ r : Fin (N - m),
      (((N - m : ℕ) : ℝ) * (r.val : ℝ) - (r.val : ℝ) ^ 2) / 2 =
      (((N - m : ℕ) : ℝ) * (∑ r : Fin (N - m), (r.val : ℝ)) -
        (∑ r : Fin (N - m), (r.val : ℝ) ^ 2)) / 2 := by
    calc ∑ r : Fin (N - m), (((N - m : ℕ) : ℝ) * (r.val : ℝ) - (r.val : ℝ) ^ 2) / 2
        = (∑ r : Fin (N - m), (((N - m : ℕ) : ℝ) * (r.val : ℝ) - (r.val : ℝ) ^ 2)) / 2 := by
          rw [← Finset.sum_div]
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsplit, sum_fin_range_id_zero, sum_fin_range_sq_zero]
  ring

lemma optWeight_sum_eq_complianceB {N m : ℕ} (_hN : 3 ≤ N) (hm : m ≤ N - 2) :
    ∑ j : Fin N, optWeight N m j = complianceB N m := by
  have hmN : m ≤ N := by omega
  rw [sum_fin_split hmN]
  have hs := optWeight_stub_sum hmN (by omega : m < N)
  have ht := optWeight_tail_sum hm
  have ht' : ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, by omega⟩ =
      ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ := rfl
  rw [ht', hs, ht]
  unfold complianceB
  ring

theorem optK_feasible {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2) :
    feasibleK (optK N m) ∧ optK N m ⟨m, by omega⟩ = 0 := by
  have hB := complianceB_pos hN hm
  refine ⟨⟨fun j => div_nonneg (optWeight_nonneg j) hB.le, ?_⟩, ?_⟩
  · unfold optK
    rw [← Finset.sum_div, optWeight_sum_eq_complianceB hN hm, div_self (ne_of_gt hB)]
  · unfold optK
    rw [optWeight_hinge_zero (by omega), zero_div]

private lemma stub_telescoping {N m : ℕ} (hm : m ≤ N) (θ : Fin N → ℝ) (i : Fin m) :
    θ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ =
      ∑ j : Fin m, if j.val ≤ i.val then
        thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ else 0 := by
  obtain ⟨k, hk⟩ := i
  dsimp only
  induction k with
  | zero =>
    have h0 : (∑ j : Fin m, if j.val ≤ 0 then thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ else 0) =
        thetaDelta θ ⟨0, lt_of_lt_of_le hk hm⟩ := by
      rw [Finset.sum_eq_single ⟨0, hk⟩]
      · simp
      · intro b _ hne
        have hb : 0 < b.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
        simp [Nat.not_le_of_lt hb]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [h0]
    simp [thetaDelta]
  | succ k ih =>
    have hk' : k < m := by omega
    have ih_val := ih hk'
    have hsplit : (∑ j : Fin m, if j.val ≤ k + 1 then
          thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ else 0) =
        (∑ j : Fin m, if j.val ≤ k then
          thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ else 0) +
        thetaDelta θ ⟨k + 1, lt_of_lt_of_le hk hm⟩ := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hset : Finset.filter (fun j : Fin m => j.val ≤ k + 1) Finset.univ =
          insert ⟨k + 1, hk⟩ (Finset.filter (fun j : Fin m => j.val ≤ k) Finset.univ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : ⟨k + 1, hk⟩ ∉ Finset.filter (fun j : Fin m => j.val ≤ k) Finset.univ := by
        simp
      rw [hset, Finset.sum_insert hnotmem]
      ring
    rw [hsplit, ← ih_val]
    have hpos : 0 < k + 1 := Nat.succ_pos k
    simp only [thetaDelta, hpos, ↓reduceDIte, Nat.add_sub_cancel]
    ring

private lemma stub_sq_bound {N m : ℕ} (hm : m ≤ N) (θ : Fin N → ℝ) (i : Fin m) :
    (θ ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) ^ 2 ≤
      ((i.val : ℝ) + 1) *
        ∑ j : Fin m, if j.val ≤ i.val then
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ^ 2 else 0 := by
  rw [stub_telescoping hm θ i]
  let S : Finset (Fin m) := Finset.filter (fun j : Fin m => j.val ≤ i.val) Finset.univ
  have h1 : (∑ j : Fin m, if j.val ≤ i.val then
      thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ else 0) =
      ∑ j ∈ S, thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
    rw [Finset.sum_filter]
  have h2 : (∑ j : Fin m, if j.val ≤ i.val then
      (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ^ 2 else 0) =
      ∑ j ∈ S, (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hm⟩) ^ 2 := by
    rw [Finset.sum_filter]
  have hcard : (S.card : ℝ) = (i.val : ℝ) + 1 := by
    have hset : S = Finset.filter (fun j : Fin m => j.val < i.val + 1) Finset.univ := by
      ext j; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, card_fin_lt m (i.val + 1) i.isLt]
    push_cast
    ring
  rw [h1, h2, ← hcard]
  exact sq_sum_le_card_mul_sum_sq

private lemma weighted_cauchy_schwarz {m : ℕ} (w x : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    (∑ i : Fin m, x i) ^ 2 ≤
      (∑ i : Fin m, w i) * (∑ i : Fin m, (x i) ^ 2 / w i) := by
  have h0 : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (w j * x i - w i * x j) ^ 2 / (w i * w j) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    exact div_nonneg (sq_nonneg _) (mul_pos (hw i) (hw j)).le
  have hexp : ∀ i j : Fin m,
      (w j * x i - w i * x j) ^ 2 / (w i * w j) =
        w j * ((x i) ^ 2 / w i) + w i * ((x j) ^ 2 / w j) - 2 * (x i * x j) := by
    intro i j
    have hi := ne_of_gt (hw i)
    have hj := ne_of_gt (hw j)
    field_simp [hi, hj]
    ring
  have h0' : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (w j * ((x i) ^ 2 / w i) + w i * ((x j) ^ 2 / w j) - 2 * (x i * x j)) := by
    refine le_trans h0 (le_of_eq ?_)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hexp i j
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib] at h0'
  have hs1 : ∑ i : Fin m, ∑ j : Fin m, w j * ((x i) ^ 2 / w i) =
      (∑ i : Fin m, (x i) ^ 2 / w i) * (∑ j : Fin m, w j) := by
    calc ∑ i : Fin m, ∑ j : Fin m, w j * ((x i) ^ 2 / w i)
        = ∑ i : Fin m, (∑ j : Fin m, w j) * ((x i) ^ 2 / w i) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul]
      _ = (∑ j : Fin m, w j) * (∑ i : Fin m, (x i) ^ 2 / w i) := by
          rw [← Finset.mul_sum]
      _ = _ := mul_comm _ _
  have hs2 : ∑ i : Fin m, ∑ j : Fin m, w i * ((x j) ^ 2 / w j) =
      (∑ i : Fin m, w i) * (∑ j : Fin m, (x j) ^ 2 / w j) := by
    calc ∑ i : Fin m, ∑ j : Fin m, w i * ((x j) ^ 2 / w j)
        = ∑ i : Fin m, w i * (∑ j : Fin m, (x j) ^ 2 / w j) := by
          refine Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul]
  have hs3 : ∑ i : Fin m, ∑ j : Fin m, 2 * (x i * x j) =
      2 * (∑ i : Fin m, x i) ^ 2 := by
    calc ∑ i : Fin m, ∑ j : Fin m, 2 * (x i * x j)
        = ∑ i : Fin m, (2 * x i) * (∑ j : Fin m, x j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          calc ∑ j : Fin m, 2 * (x i * x j) = ∑ j : Fin m, (2 * x i) * x j :=
                Finset.sum_congr rfl fun j _ => by ring
            _ = (2 * x i) * (∑ j : Fin m, x j) := by rw [← Finset.mul_sum]
      _ = (∑ i : Fin m, 2 * x i) * (∑ j : Fin m, x j) := by rw [← Finset.sum_mul]
      _ = (2 * ∑ i : Fin m, x i) * (∑ j : Fin m, x j) := by rw [← Finset.mul_sum]
      _ = 2 * (∑ i : Fin m, x i) ^ 2 := by ring
  rw [hs1, hs2, hs3] at h0'
  linarith

private lemma tail_lagrange {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    ∑ r : Fin n, (y r - (∑ s : Fin n, y s) / (n : ℝ)) ^ 2 =
      (1 / (n : ℝ)) * ∑ a : Fin n, ∑ b : Fin n,
        if a.val < b.val then (y b - y a) ^ 2 else 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hn
  let S := ∑ s : Fin n, y s
  have hlhs : ∑ r : Fin n, (y r - S / (n : ℝ)) ^ 2 =
      (∑ r : Fin n, (y r) ^ 2) - S ^ 2 / (n : ℝ) := by
    calc ∑ r : Fin n, (y r - S / (n : ℝ)) ^ 2
        = ∑ r : Fin n, ((y r) ^ 2 - 2 * (S / (n : ℝ)) * y r + (S / (n : ℝ)) ^ 2) := by
          refine Finset.sum_congr rfl fun r _ => by ring
      _ = (∑ r : Fin n, (y r) ^ 2) - 2 * (S / (n : ℝ)) * S + (n : ℝ) * (S / (n : ℝ)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ = _ := by field_simp [hn_ne]; ring
  have hsymm : ∑ a : Fin n, ∑ b : Fin n, (y b - y a) ^ 2 =
      2 * ∑ a : Fin n, ∑ b : Fin n, if a.val < b.val then (y b - y a) ^ 2 else 0 := by
    have hsplit : ∀ a b : Fin n, (y b - y a) ^ 2 =
        (if a.val < b.val then (y b - y a) ^ 2 else 0) +
        (if b.val < a.val then (y a - y b) ^ 2 else 0) := by
      intro a b
      rcases lt_trichotomy a.val b.val with h | h | h
      · simp [h, not_lt_of_gt h]
      · have : a = b := Fin.ext h
        subst this
        simp
      · simp [h, not_lt_of_gt h]
        ring
    calc ∑ a : Fin n, ∑ b : Fin n, (y b - y a) ^ 2
        = ∑ a : Fin n, ∑ b : Fin n,
            ((if a.val < b.val then (y b - y a) ^ 2 else 0) +
             (if b.val < a.val then (y a - y b) ^ 2 else 0)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b
      _ = (∑ a : Fin n, ∑ b : Fin n, if a.val < b.val then (y b - y a) ^ 2 else 0) +
          (∑ a : Fin n, ∑ b : Fin n, if b.val < a.val then (y a - y b) ^ 2 else 0) := by
          simp_rw [Finset.sum_add_distrib]
      _ = 2 * ∑ a : Fin n, ∑ b : Fin n, if a.val < b.val then (y b - y a) ^ 2 else 0 := by
          have hcomm : (∑ a : Fin n, ∑ b : Fin n, if b.val < a.val then (y a - y b) ^ 2 else 0) =
              ∑ a : Fin n, ∑ b : Fin n, if a.val < b.val then (y b - y a) ^ 2 else 0 := by
            rw [Finset.sum_comm]
          rw [hcomm]
          ring
  have hfull : ∑ a : Fin n, ∑ b : Fin n, (y b - y a) ^ 2 =
      2 * (n : ℝ) * (∑ r : Fin n, (y r) ^ 2) - 2 * S ^ 2 := by
    calc ∑ a : Fin n, ∑ b : Fin n, (y b - y a) ^ 2
        = ∑ a : Fin n, ∑ b : Fin n, ((y b) ^ 2 + (y a) ^ 2 - 2 * (y b * y a)) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a : Fin n, ∑ b : Fin n, (y b) ^ 2) +
          (∑ a : Fin n, ∑ b : Fin n, (y a) ^ 2) -
          (∑ a : Fin n, ∑ b : Fin n, 2 * (y b * y a)) := by
          simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = 2 * (n : ℝ) * (∑ r : Fin n, (y r) ^ 2) - 2 * S ^ 2 := by
          have ha : ∑ _a : Fin n, ∑ b : Fin n, (y b) ^ 2 = (n : ℝ) * ∑ r : Fin n, (y r) ^ 2 := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          have hb : ∑ a : Fin n, ∑ _b : Fin n, (y a) ^ 2 = (n : ℝ) * ∑ r : Fin n, (y r) ^ 2 := by
            simp_rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
          have hc : ∑ a : Fin n, ∑ b : Fin n, 2 * (y b * y a) = 2 * S ^ 2 := by
            calc ∑ a : Fin n, ∑ b : Fin n, 2 * (y b * y a)
                = ∑ a : Fin n, (2 * y a) * S := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  calc ∑ b : Fin n, 2 * (y b * y a) = ∑ b : Fin n, (2 * y a) * y b :=
                        Finset.sum_congr rfl fun b _ => by ring
                    _ = (2 * y a) * S := by rw [← Finset.mul_sum]
              _ = (∑ a : Fin n, 2 * y a) * S := by rw [← Finset.sum_mul]
              _ = (2 * S) * S := by rw [← Finset.mul_sum]
              _ = 2 * S ^ 2 := by ring
          rw [ha, hb, hc]
          ring
  rw [hlhs]
  have hrhs : ∑ a : Fin n, ∑ b : Fin n, (if a.val < b.val then (y b - y a) ^ 2 else 0) =
      (n : ℝ) * (∑ r : Fin n, (y r) ^ 2) - S ^ 2 := by
    linarith
  rw [hrhs]
  field_simp [hn_ne]

private lemma tail_telescoping_nat {N m : ℕ} (_hm : m ≤ N - 2) (θ : Fin N → ℝ)
    (av d : ℕ) (hb : av + 1 + d < N - m) :
    θ ⟨m + (av + 1 + d), by omega⟩ - θ ⟨m + av, by omega⟩ =
      ∑ r : Fin (N - m - 1),
        if av ≤ r.val ∧ r.val < av + 1 + d then
          thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0 := by
  induction d with
  | zero =>
    have hsum : (∑ r : Fin (N - m - 1),
        if av ≤ r.val ∧ r.val < av + 1 + 0 then
          thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0) =
        thetaDelta θ ⟨m + av + 1, by omega⟩ := by
      rw [Finset.sum_eq_single ⟨av, by omega⟩]
      · simp
      · intro r _ hne
        have hr : r.val ≠ av := fun h => hne (Fin.ext h)
        exact ite_eq_right_iff.mpr (fun h => absurd (by omega : r.val = av) hr)
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    rw [hsum]
    have hpos : 0 < m + av + 1 := by omega
    simp only [thetaDelta, hpos, ↓reduceDIte, Nat.add_sub_cancel]
    have h1 := fin_congr_app θ (by omega : m + (av + 1 + 0) < N) (by omega : m + av + 1 < N) (by omega)
    rw [h1]
  | succ d ih =>
    have hb' : av + 1 + d < N - m := by omega
    have ih_val := ih hb'
    have hsplit : (∑ r : Fin (N - m - 1),
        if av ≤ r.val ∧ r.val < av + 1 + (d + 1) then
          thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0) =
        (∑ r : Fin (N - m - 1),
          if av ≤ r.val ∧ r.val < av + 1 + d then
            thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0) +
        thetaDelta θ ⟨m + (av + 1 + d) + 1, by omega⟩ := by
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      have hset : Finset.filter (fun r : Fin (N - m - 1) =>
            av ≤ r.val ∧ r.val < av + 1 + (d + 1)) Finset.univ =
          insert ⟨av + 1 + d, by omega⟩
            (Finset.filter (fun r : Fin (N - m - 1) =>
              av ≤ r.val ∧ r.val < av + 1 + d) Finset.univ) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : ⟨av + 1 + d, by omega⟩ ∉
          Finset.filter (fun r : Fin (N - m - 1) => av ≤ r.val ∧ r.val < av + 1 + d) Finset.univ := by
        simp
      rw [hset, Finset.sum_insert hnotmem]
      ring
    rw [hsplit, ← ih_val]
    have hpos : 0 < m + (av + 1 + d) + 1 := by omega
    simp only [thetaDelta, hpos, ↓reduceDIte, Nat.add_sub_cancel]
    have heq1 := fin_congr_app θ (by omega : m + (av + 1 + (d + 1)) < N)
      (by omega : m + (av + 1 + d) + 1 < N) (by omega)
    have heq2 := fin_congr_app θ (by omega : m + (av + 1 + d) < N)
      (by omega : m + (av + 1 + d) + 1 - 1 < N) (by omega)
    rw [heq1, heq2]
    ring

private lemma tail_telescoping {N m : ℕ} (hm : m ≤ N - 2) (θ : Fin N → ℝ)
    (a b : Fin (N - m)) (hab : a.val < b.val) :
    θ ⟨m + b.val, by omega⟩ - θ ⟨m + a.val, by omega⟩ =
      ∑ r : Fin (N - m - 1),
        if a.val ≤ r.val ∧ r.val < b.val then
          thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0 := by
  obtain ⟨d, hbv⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have h1 := tail_telescoping_nat hm θ a.val d (by omega)
  have hidx := fin_congr_app θ (by omega : m + b.val < N)
    (by omega : m + (a.val + 1 + d) < N) (by omega)
  rw [hidx, h1]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcond : (a.val ≤ r.val ∧ r.val < a.val + 1 + d) ↔ (a.val ≤ r.val ∧ r.val < b.val) := by
    omega
  simp only [hcond]

private lemma tail_pair_cs {N m : ℕ} (hm : m ≤ N - 2) (θ : Fin N → ℝ)
    (a b : Fin (N - m)) (hab : a.val < b.val) :
    (θ ⟨m + b.val, by omega⟩ - θ ⟨m + a.val, by omega⟩) ^ 2 ≤
      ((b.val - a.val : ℕ) : ℝ) *
        ∑ r : Fin (N - m - 1),
          if a.val ≤ r.val ∧ r.val < b.val then
            (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0 := by
  rw [tail_telescoping hm θ a b hab]
  let S : Finset (Fin (N - m - 1)) :=
    Finset.filter (fun r : Fin (N - m - 1) => a.val ≤ r.val ∧ r.val < b.val) Finset.univ
  have h1 : (∑ r : Fin (N - m - 1),
      if a.val ≤ r.val ∧ r.val < b.val then
        thetaDelta θ ⟨m + r.val + 1, by omega⟩ else 0) =
      ∑ r ∈ S, thetaDelta θ ⟨m + r.val + 1, by omega⟩ := by
    rw [Finset.sum_filter]
  have h2 : (∑ r : Fin (N - m - 1),
      if a.val ≤ r.val ∧ r.val < b.val then
        (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0) =
      ∑ r ∈ S, (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
    rw [Finset.sum_filter]
  have hcard : S.card = b.val - a.val := by
    exact card_fin_Ico_lt (N - m - 1) a.val b.val (Nat.le_of_lt hab) (by omega)
  rw [h1, h2, ← hcard]
  exact sq_sum_le_card_mul_sum_sq

private lemma tail_coeff_sum (n r : ℕ) (hr : r < n - 1) :
    (∑ a : Fin n, ∑ b : Fin n,
      if a.val ≤ r ∧ r < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) =
      ((r + 1 : ℕ) : ℝ) * ((n - (r + 1) : ℕ) : ℝ) * (n : ℝ) / 2 := by
  have hrew : ∀ a b : Fin n,
      (if a.val ≤ r ∧ r < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) =
        (if a.val ≤ r then (1 : ℝ) else 0) * (if r < b.val then (b.val : ℝ) else 0) -
        (if a.val ≤ r then (a.val : ℝ) else 0) * (if r < b.val then (1 : ℝ) else 0) := by
    intro a b
    by_cases ha : a.val ≤ r <;> by_cases hb : r < b.val
    · have : a.val ≤ b.val := by omega
      simp [ha, hb, Nat.cast_sub this]
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
  simp_rw [hrew, Finset.sum_sub_distrib]
  have hf1 : ∀ f g : Fin n → ℝ,
      (∑ a : Fin n, ∑ b : Fin n, f a * g b) = (∑ a : Fin n, f a) * (∑ b : Fin n, g b) := by
    intro f g
    calc ∑ a : Fin n, ∑ b : Fin n, f a * g b
        = ∑ a : Fin n, f a * (∑ b : Fin n, g b) := by
          refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
      _ = _ := by rw [← Finset.sum_mul]
  rw [hf1, hf1]
  have hc1 : ∑ a : Fin n, (if a.val ≤ r then (1 : ℝ) else 0) = ((r + 1 : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : Finset.filter (fun a : Fin n => a.val ≤ r) Finset.univ =
        Finset.filter (fun a : Fin n => a.val < r + 1) Finset.univ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset, card_fin_lt n (r + 1) (by omega), mul_one]
  have hc2 : ∑ a : Fin n, (if a.val ≤ r then (a.val : ℝ) else 0) =
      ((r + 1 : ℕ) : ℝ) * (r : ℝ) / 2 := by
    have heq : (∑ a : Fin n, if a.val ≤ r then (a.val : ℝ) else 0) =
        ∑ a : Fin (r + 1), (a.val : ℝ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun a ha => ⟨a.val, Nat.lt_succ_of_le (Finset.mem_filter.mp ha).2⟩)
        ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_univ _
      · intro a1 _ a2 _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro b _
        refine ⟨⟨b.val, by have := b.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ b.isLt⟩, rfl⟩
      · intro a _; rfl
    rw [heq, sum_fin_range_id_zero]
    push_cast
    ring
  have hd1 : ∑ b : Fin n, (if r < b.val then (1 : ℝ) else 0) = ((n - (r + 1) : ℕ) : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hset : Finset.filter (fun b : Fin n => r < b.val) Finset.univ =
        Finset.filter (fun b : Fin n => r + 1 ≤ b.val ∧ b.val < n) Finset.univ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := b.isLt
      omega
    rw [hset, card_fin_Ico_lt n (r + 1) n (by omega) le_rfl, mul_one]
  have hd2 : ∑ b : Fin n, (if r < b.val then (b.val : ℝ) else 0) =
      ((n - (r + 1) : ℕ) : ℝ) * (((r + 1 : ℕ) : ℝ) + ((n : ℝ) - 1)) / 2 := by
    have hsplit : (∑ b : Fin n, (b.val : ℝ)) =
        (∑ b : Fin n, if b.val ≤ r then (b.val : ℝ) else 0) +
        (∑ b : Fin n, if r < b.val then (b.val : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b.val ≤ r
      · simp [h, not_lt_of_ge h]
      · simp [h, lt_of_not_ge h]
    have hle : ∑ b : Fin n, (if b.val ≤ r then (b.val : ℝ) else 0) =
        ((r + 1 : ℕ) : ℝ) * (r : ℝ) / 2 := hc2
    rw [sum_fin_range_id_zero, hle] at hsplit
    have hnr : ((n - (r + 1) : ℕ) : ℝ) = (n : ℝ) - ((r + 1 : ℕ) : ℝ) :=
      Nat.cast_sub (by omega)
    rw [hnr]
    push_cast at hsplit ⊢
    linarith
  rw [hc1, hc2, hd1, hd2]
  have hnr : ((n - (r + 1) : ℕ) : ℝ) = (n : ℝ) - ((r + 1 : ℕ) : ℝ) :=
    Nat.cast_sub (by omega)
  rw [hnr]
  push_cast
  ring

private lemma stub_part_bound {N m : ℕ} (hmN : m ≤ N) (hmn : m < N) (θ : Fin N → ℝ) :
    (∑ i : Fin m, (θ ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩) ^ 2) +
        (∑ i : Fin m, θ ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩) ^ 2 / ((N - m : ℕ) : ℝ) ≤
      ∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ *
        (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
  have hn_Rpos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast (by omega : 0 < N - m)
  let x : Fin m → ℝ := fun i => θ ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩
  have hstub1 : ∑ i : Fin m, (x i) ^ 2 ≤
      ∑ j : Fin m, (∑ i : Fin m, if j.val ≤ i.val then ((i.val : ℝ) + 1) else 0) *
        (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
    have h1 : ∑ i : Fin m, (x i) ^ 2 ≤
        ∑ i : Fin m, ((i.val : ℝ) + 1) *
          ∑ j : Fin m, if j.val ≤ i.val then
            (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 else 0 :=
      Finset.sum_le_sum fun i _ => stub_sq_bound hmN θ i
    refine le_trans h1 ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine le_of_eq (Finset.sum_congr rfl fun j _ => ?_)
    have hite : ∀ i : Fin m,
        ((i.val : ℝ) + 1) * (if j.val ≤ i.val then
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 else 0) =
        (if j.val ≤ i.val then ((i.val : ℝ) + 1) else 0) *
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
      intro i
      split_ifs <;> ring
    simp_rw [hite, ← Finset.sum_mul]
  have hstub2 : (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ) ≤
      ∑ j : Fin m, (∑ i : Fin m, if j.val ≤ i.val then tParam N m else 0) *
        (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
    have hcs := weighted_cauchy_schwarz (fun i : Fin m => (i.val : ℝ) + 1) x
      (fun i => by positivity)
    have hsum_w : ∑ i : Fin m, ((i.val : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 :=
      sum_fin_id_real m
    have hdiv : ∑ i : Fin m, (x i) ^ 2 / ((i.val : ℝ) + 1) ≤
        ∑ i : Fin m, ∑ j : Fin m, if j.val ≤ i.val then
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (i.val : ℝ) + 1)]
      calc (x i) ^ 2 ≤ ((i.val : ℝ) + 1) * _ := stub_sq_bound hmN θ i
        _ = _ * ((i.val : ℝ) + 1) := mul_comm _ _
    have hswap : (∑ i : Fin m, ∑ j : Fin m, if j.val ≤ i.val then
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 else 0) =
        ∑ j : Fin m, (∑ i : Fin m, if j.val ≤ i.val then (1 : ℝ) else 0) *
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hite : ∀ i : Fin m,
          (if j.val ≤ i.val then (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 else 0) =
          (if j.val ≤ i.val then (1 : ℝ) else 0) *
            (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
        intro i; split_ifs <;> ring
      simp_rw [hite, ← Finset.sum_mul]
    rw [hswap] at hdiv
    have ht_nonneg : 0 ≤ tParam N m := by unfold tParam; positivity
    have hcombine : (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ) ≤
        tParam N m * ∑ j : Fin m, (∑ i : Fin m, if j.val ≤ i.val then (1 : ℝ) else 0) *
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2 := by
      rw [hsum_w] at hcs
      have h1 : (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ) ≤
          ((m : ℝ) * ((m : ℝ) + 1) / 2 / ((N - m : ℕ) : ℝ)) *
            (∑ i : Fin m, (x i) ^ 2 / ((i.val : ℝ) + 1)) := by
        calc (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ)
            ≤ ((m : ℝ) * ((m : ℝ) + 1) / 2 * (∑ i : Fin m, (x i) ^ 2 / ((i.val : ℝ) + 1))) /
                ((N - m : ℕ) : ℝ) := div_le_div_of_nonneg_right hcs hn_Rpos.le
          _ = _ := by ring
      have ht_eq : (m : ℝ) * ((m : ℝ) + 1) / 2 / ((N - m : ℕ) : ℝ) = tParam N m := by
        unfold tParam; ring
      rw [ht_eq] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hdiv ht_nonneg)
    refine le_trans hcombine (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  refine le_trans (add_le_add hstub1 hstub2) (le_of_eq ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul]
  congr 1
  rw [← Finset.sum_add_distrib]
  simp only [optWeight, j.isLt, ↓reduceIte]
  rw [sum_fin_Ico_eq_sum_ite j.isLt (tParam N m)]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

private lemma tail_part_bound {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2) (θ : Fin N → ℝ) :
    let y : Fin (N - m) → ℝ := fun r => θ ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩
    let ybar : ℝ := (∑ r : Fin (N - m), y r) / ((N - m : ℕ) : ℝ)
    ∑ r : Fin (N - m), (y r - ybar) ^ 2 ≤
      ∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ *
        (thetaDelta θ ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩) ^ 2 := by
  intro y ybar
  have hn_pos : 0 < N - m := by omega
  have hn_Rpos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast hn_pos
  rw [tail_lagrange hn_pos y]
  have hpair : ∑ a : Fin (N - m), ∑ b : Fin (N - m),
        (if a.val < b.val then (y b - y a) ^ 2 else 0) ≤
      ∑ a : Fin (N - m), ∑ b : Fin (N - m),
        (if a.val < b.val then ((b.val - a.val : ℕ) : ℝ) *
          ∑ r : Fin (N - m - 1),
            if a.val ≤ r.val ∧ r.val < b.val then
              (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0
        else 0) := by
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with hab
    · exact tail_pair_cs hm θ a b hab
    · exact le_rfl
  have hswap : (1 / ((N - m : ℕ) : ℝ)) *
      (∑ a : Fin (N - m), ∑ b : Fin (N - m),
        if a.val < b.val then ((b.val - a.val : ℕ) : ℝ) *
          ∑ r : Fin (N - m - 1),
            if a.val ≤ r.val ∧ r.val < b.val then
              (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0
        else 0) =
      ∑ r : Fin (N - m - 1),
        ((r.val + 1 : ℕ) : ℝ) * ((N - m - (r.val + 1) : ℕ) : ℝ) / 2 *
          (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
    have hre : ∀ a b : Fin (N - m),
        (if a.val < b.val then ((b.val - a.val : ℕ) : ℝ) *
          ∑ r : Fin (N - m - 1),
            if a.val ≤ r.val ∧ r.val < b.val then
              (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0
        else 0) =
        ∑ r : Fin (N - m - 1),
          (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
            (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
      intro a b
      by_cases hab : a.val < b.val
      · rw [ite_eq_left_iff.mpr (fun h => absurd hab h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hab)]
        symm
        refine Finset.sum_eq_zero fun r _ => ?_
        have hnot : ¬ (a.val ≤ r.val ∧ r.val < b.val) := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), zero_mul]
    have hrew_sum : (∑ a : Fin (N - m), ∑ b : Fin (N - m),
          if a.val < b.val then ((b.val - a.val : ℕ) : ℝ) *
            ∑ r : Fin (N - m - 1),
              if a.val ≤ r.val ∧ r.val < b.val then
                (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 else 0
          else 0) =
        ∑ a : Fin (N - m), ∑ b : Fin (N - m), ∑ r : Fin (N - m - 1),
          (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
            (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hre a b
    rw [hrew_sum]
    have hcomm1 : (∑ a : Fin (N - m), ∑ b : Fin (N - m), ∑ r : Fin (N - m - 1),
          (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
            (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2) =
        ∑ r : Fin (N - m - 1),
          (∑ a : Fin (N - m), ∑ b : Fin (N - m),
            if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
            (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
      calc (∑ a : Fin (N - m), ∑ b : Fin (N - m), ∑ r : Fin (N - m - 1),
              (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
                (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2)
          = ∑ a : Fin (N - m), ∑ r : Fin (N - m - 1), ∑ b : Fin (N - m),
              (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
                (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ r : Fin (N - m - 1), ∑ a : Fin (N - m), ∑ b : Fin (N - m),
              (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
                (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := Finset.sum_comm
        _ = _ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            calc ∑ a : Fin (N - m), ∑ b : Fin (N - m),
                  (if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
                    (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2
                = ∑ a : Fin (N - m), (∑ b : Fin (N - m),
                    if a.val ≤ r.val ∧ r.val < b.val then ((b.val - a.val : ℕ) : ℝ) else 0) *
                      (thetaDelta θ ⟨m + r.val + 1, by omega⟩) ^ 2 := by
                  refine Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul]
              _ = _ := by rw [← Finset.sum_mul]
    rw [hcomm1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [tail_coeff_sum (N - m) r.val r.isLt]
    have hn_ne := ne_of_gt hn_Rpos
    field_simp [hn_ne]
  have h1 := mul_le_mul_of_nonneg_left hpair (by positivity : 0 ≤ 1 / ((N - m : ℕ) : ℝ))
  rw [hswap] at h1
  refine le_trans h1 (le_of_eq ?_)
  have hn_eq : N - m = 1 + (N - m - 1) := by omega
  let e : Fin 1 ⊕ Fin (N - m - 1) ≃ Fin (N - m) := finSumFinEquiv.trans (finCongr hn_eq.symm)
  rw [← Fintype.sum_equiv e (fun x => optWeight N m ⟨m + (e x).val, by omega⟩ *
    (thetaDelta θ ⟨m + (e x).val, by omega⟩) ^ 2) _ (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  have hz0 : ∑ x : Fin 1, optWeight N m ⟨m + (e (Sum.inl x)).val, by omega⟩ *
      (thetaDelta θ ⟨m + (e (Sum.inl x)).val, by omega⟩) ^ 2 = 0 := by
    rw [Fin.sum_univ_one]
    have hidx0 : m + (e (Sum.inl 0)).val = m := by simp [e]
    have heq0 : (⟨m + (e (Sum.inl 0)).val, by omega⟩ : Fin N) = ⟨m, by omega⟩ :=
      Fin.ext hidx0
    rw [heq0, optWeight_hinge_zero (by omega), zero_mul]
  rw [hz0, zero_add]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hidx : m + (e (Sum.inr r)).val = m + r.val + 1 := by
    simp [e]
    omega
  have heq_r : (⟨m + (e (Sum.inr r)).val, by omega⟩ : Fin N) = ⟨m + r.val + 1, by omega⟩ :=
    Fin.ext hidx
  rw [heq_r]
  have hnot1 : ¬ (m + r.val + 1 < m) := by omega
  have hnot2 : ¬ (m + r.val + 1 = m) := by omega
  simp only [optWeight, hnot1, hnot2, ↓reduceIte]
  have hsub1 : m + r.val + 1 - m = r.val + 1 := by omega
  have hsub2 : N - (m + r.val + 1) = N - m - (r.val + 1) := by omega
  rw [hsub1, hsub2]

theorem stub_and_tail_cauchy_lower_bound {N m : ℕ} (hN : 3 ≤ N) (hm : m ≤ N - 2)
    (θ : Fin N → ℝ) (hzero : sumZero θ) :
    (1 / complianceB N m) * ∑ i : Fin N, (θ i) ^ 2 ≤ energy (optK N m) θ := by
  have hB := complianceB_pos hN hm
  have hmN : m ≤ N := by omega
  have hn_pos : 0 < N - m := by omega
  have hn_Rpos : (0 : ℝ) < (N - m : ℕ) := by exact_mod_cast hn_pos
  let x : Fin m → ℝ := fun i => θ ⟨i.val, lt_of_lt_of_le i.isLt hmN⟩
  let y : Fin (N - m) → ℝ := fun r => θ ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩
  have hsum_xy : (∑ i : Fin m, x i) + (∑ r : Fin (N - m), y r) = 0 := by
    unfold sumZero at hzero
    rw [sum_fin_split hmN] at hzero
    exact hzero
  let ybar : ℝ := (∑ r : Fin (N - m), y r) / ((N - m : ℕ) : ℝ)
  have hybar_sq : ((N - m : ℕ) : ℝ) * ybar ^ 2 =
      (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ) := by
    have hsum_y : ∑ r : Fin (N - m), y r = - ∑ i : Fin m, x i := by linarith
    dsimp [ybar]
    rw [hsum_y]
    have hn_ne := ne_of_gt hn_Rpos
    field_simp [hn_ne]
  have hnorm_split : ∑ i : Fin N, (θ i) ^ 2 =
      (∑ i : Fin m, (x i) ^ 2) +
      (∑ i : Fin m, x i) ^ 2 / ((N - m : ℕ) : ℝ) +
      ∑ r : Fin (N - m), (y r - ybar) ^ 2 := by
    rw [sum_fin_split hmN]
    have hy_decomp : ∑ r : Fin (N - m), (y r) ^ 2 =
        ((N - m : ℕ) : ℝ) * ybar ^ 2 + ∑ r : Fin (N - m), (y r - ybar) ^ 2 := by
      have hsy : ∑ r : Fin (N - m), y r = ((N - m : ℕ) : ℝ) * ybar := by
        dsimp [ybar]
        field_simp [ne_of_gt hn_Rpos]
      calc ∑ r : Fin (N - m), (y r) ^ 2
          = ((N - m : ℕ) : ℝ) * ybar ^ 2 +
              ∑ r : Fin (N - m), ((y r) ^ 2 - 2 * ybar * y r + ybar ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsy]
            ring
        _ = ((N - m : ℕ) : ℝ) * ybar ^ 2 + ∑ r : Fin (N - m), (y r - ybar) ^ 2 := by
            congr 1
            refine Finset.sum_congr rfl fun r _ => by ring
    change (∑ i : Fin m, (x i) ^ 2) + (∑ r : Fin (N - m), (y r) ^ 2) = _
    rw [hy_decomp, hybar_sq]
    ring
  have htotal : ∑ i : Fin N, (θ i) ^ 2 ≤
      ∑ j : Fin N, optWeight N m j * (thetaDelta θ j) ^ 2 := by
    rw [hnorm_split]
    have hs := stub_part_bound hmN (by omega : m < N) θ
    have ht := tail_part_bound hN hm θ
    have hsum_eq : (∑ j : Fin N, optWeight N m j * (thetaDelta θ j) ^ 2) =
        (∑ j : Fin m, optWeight N m ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩ *
          (thetaDelta θ ⟨j.val, lt_of_lt_of_le j.isLt hmN⟩) ^ 2) +
        (∑ r : Fin (N - m), optWeight N m ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩ *
          (thetaDelta θ ⟨m + r.val, add_lt_of_lt_sub_left r.isLt⟩) ^ 2) :=
      sum_fin_split hmN (fun j => optWeight N m j * (thetaDelta θ j) ^ 2)
    rw [hsum_eq]
    exact add_le_add hs ht
  have henergy_eq : complianceB N m * energy (optK N m) θ =
      ∑ j : Fin N, optWeight N m j * (thetaDelta θ j) ^ 2 := by
    unfold energy optK
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hB)]
  rw [one_div, inv_mul_le_iff₀ hB, henergy_eq]
  exact htotal

end

end DiscreteEulerColumn
