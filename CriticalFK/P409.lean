import CriticalFK.S21StatementsRecords

/-! P409: U11.3-DepthPacking (p.204). The greedy retained depths are separated,
every request walks down to a retained depth with a long preceding gap, and one
retained depth pays at most `log (gap / width) / log R` levels. No hypotheses. -/
noncomputable section
open scoped BigOperators Classical
namespace CriticalFK.P409
open CriticalFK.S21

/-! ### The greedy selection -/

/-- One step of the greedy deletion. -/
def step {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) (kept : List (Fin m)) (i : Fin m) : List (Fin m) :=
  if ∀ k ∈ kept, M * w i < |x i - x k| then kept ++ [i] else kept

def Sep {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) (K : List (Fin m)) : Prop :=
  ∀ i ∈ K, ∀ k ∈ K, i ≠ k → M * w i < |x i - x k|

theorem fold_spec {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) :
    ∀ (l K : List (Fin m)), l.Pairwise (fun a b => w a ≤ w b) →
      (∀ k ∈ K, ∀ i ∈ l, w k ≤ w i) → Sep x w M K →
      (∀ k ∈ K, k ∈ l.foldl (step x w M) K) ∧ Sep x w M (l.foldl (step x w M) K) ∧
      ∀ i ∈ l, ∃ k ∈ l.foldl (step x w M) K, w k ≤ w i ∧ |x i - x k| ≤ M * w i := by
  intro l
  induction l with
  | nil => intro K _ _ hs; exact ⟨fun k hk => hk, hs, by simp⟩
  | cons a l ih =>
    intro K hl hK hs
    rw [List.pairwise_cons] at hl
    rw [List.foldl_cons]
    by_cases h : ∀ k ∈ K, M * w a < |x a - x k|
    · have e : step x w M K a = K ++ [a] := ite_eq_left h
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih (K ++ [a]) hl.2 (by
        intro k hk i hi
        rcases List.mem_append.1 hk with hk | hk
        · exact hK k hk i (List.mem_cons_of_mem _ hi)
        · rw [List.mem_singleton.1 hk]; exact hl.1 i hi) (by
        intro i hi k hk hik
        rcases List.mem_append.1 hi with hi | hi <;> rcases List.mem_append.1 hk with hk | hk
        · exact hs i hi k hk hik
        · rw [List.mem_singleton.1 hk, abs_sub_comm]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hK i hi a List.mem_cons_self) hM) (h i hi)
        · rw [List.mem_singleton.1 hi]; exact h k hk
        · exact absurd ((List.mem_singleton.1 hi).trans (List.mem_singleton.1 hk).symm) hik)
      refine ⟨fun k hk => h1 k (List.mem_append_left _ hk), h2, ?_⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · exact ⟨i, h1 i (by simp), le_rfl, by simpa using mul_nonneg hM (hw i)⟩
      · exact h3 i hi
    · have e : step x w M K a = K := ite_eq_right h
      rw [e]
      obtain ⟨h1, h2, h3⟩ := ih K hl.2
        (fun k hk i hi => hK k hk i (List.mem_cons_of_mem _ hi)) hs
      refine ⟨h1, h2, ?_⟩
      intro i hi
      rcases List.mem_cons.1 hi with rfl | hi
      · push Not at h
        obtain ⟨k, hk, hk'⟩ := h
        exact ⟨k, h1 k hk, hK k hk i List.mem_cons_self, hk'⟩
      · exact h3 i hi

theorem retained_spec {m : ℕ} (x w : Fin m → ℝ) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ i, 0 ≤ w i) :
    (∀ i ∈ retainedDepths x w M, ∀ k ∈ retainedDepths x w M, i ≠ k → M * w i < |x i - x k|) ∧
    ∀ i, ∃ k ∈ retainedDepths x w M, w k ≤ w i ∧ |x i - x k| ≤ M * w i := by
  set le : Fin m → Fin m → Bool := fun i j => decide (w i < w j ∨ (w i = w j ∧ i ≤ j)) with hle
  have hsort : ((List.ofFn (fun i : Fin m => i)).mergeSort le).Pairwise
      (fun a b => w a ≤ w b) := by
    refine (List.pairwise_mergeSort (le := le) ?_ ?_ _).imp ?_
    · intro a b c hab hbc
      simp only [hle, decide_eq_true_eq] at *
      rcases hab with h | ⟨h, h'⟩ <;> rcases hbc with g | ⟨g, g'⟩
      · exact Or.inl (h.trans g)
      · exact Or.inl (g ▸ h)
      · exact Or.inl (h ▸ g)
      · exact Or.inr ⟨h.trans g, h'.trans g'⟩
    · intro a b
      simp only [hle, Bool.or_eq_true, decide_eq_true_eq]
      rcases lt_trichotomy (w a) (w b) with h | h | h
      · exact Or.inl (Or.inl h)
      · rcases le_total a b with g | g
        · exact Or.inl (Or.inr ⟨h, g⟩)
        · exact Or.inr (Or.inr ⟨h.symm, g⟩)
      · exact Or.inr (Or.inl h)
    · intro a b hab
      simp only [hle, decide_eq_true_eq] at hab
      rcases hab with h | h
      · exact h.le
      · exact h.1.le
  have e : greedyDepths x w M =
      ((List.ofFn (fun i : Fin m => i)).mergeSort le).foldl (step x w M) [] := by
    unfold greedyDepths step
    rfl
  obtain ⟨-, h2, h3⟩ := fold_spec x w M hM hw _ [] hsort (by simp) (by intro i hi; simp at hi)
  rw [← e] at h2 h3
  constructor
  · intro i hi k hk
    exact h2 i (List.mem_toFinset.1 hi) k (List.mem_toFinset.1 hk)
  · intro i
    obtain ⟨k, hk, h⟩ := h3 i (List.mem_mergeSort.2 (by simp))
    exact ⟨k, List.mem_toFinset.2 hk, h⟩

/-! ### Preceding gaps -/

theorem gap_cases {m : ℕ} (x : Fin m → ℝ) (S : Finset (Fin m)) (i : Fin m) :
    precedingGap x S i = x i ∨
    ∃ k ∈ S, x k < x i ∧ precedingGap x S i = x i - x k := by
  unfold precedingGap
  by_cases h : (S.filter fun k => x k < x i).Nonempty
  · right
    obtain ⟨k, hk, e⟩ := Finset.exists_mem_eq_sup' h x
    refine ⟨k, (Finset.mem_filter.1 hk).1, (Finset.mem_filter.1 hk).2, ?_⟩
    simp only [dite_eq_left h, e]
  · left
    simp only [dite_eq_right h, sub_zero]

/-- Walk to the left until the preceding gap is at least `P`. -/
theorem walk {m : ℕ} (x w : Fin m → ℝ) (S : Finset (Fin m)) (P W : ℝ) (hP : 0 < P)
    (hs : ∀ i ∈ S, ∀ k ∈ S, x k < x i → x i - x k < P → w k ≤ W) :
    ∀ (n : ℕ) (k : Fin m), k ∈ S → (S.filter fun l => x l < x k).card ≤ n → w k ≤ W →
      (n + 1) * P ≤ x k →
      ∃ p ∈ S, w p ≤ W ∧ P ≤ precedingGap x S p ∧ x k - n * P ≤ x p ∧ x p ≤ x k := by
  intro n
  induction n with
  | zero =>
    intro k hk hc hw hx
    refine ⟨k, hk, hw, ?_, by simp, le_rfl⟩
    rcases gap_cases x S k with h | ⟨p, hp, hlt, -⟩
    · rw [h]; simpa using hx
    · have : p ∈ S.filter fun l => x l < x k := Finset.mem_filter.2 ⟨hp, hlt⟩
      rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc)] at this
      simp at this
  | succ n ih =>
    intro k hk hc hw hx
    push_cast at hx ⊢
    have hn : (0 : ℝ) ≤ n * P := by positivity
    by_cases hg : P ≤ precedingGap x S k
    · exact ⟨k, hk, hw, hg, by linarith, le_rfl⟩
    · rcases gap_cases x S k with h | ⟨p, hp, hlt, h⟩
      · exact absurd (by rw [h]; linarith) hg
      · have hlt' : x k - x p < P := by rw [← h]; exact not_le.1 hg
        have hcard : (S.filter fun l => x l < x p).card < (S.filter fun l => x l < x k).card := by
          refine Finset.card_lt_card ⟨fun l hl => ?_, fun hsub => ?_⟩
          · rw [Finset.mem_filter] at hl ⊢
            exact ⟨hl.1, hl.2.trans hlt⟩
          · exact lt_irrefl _ (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hp, hlt⟩))).2
        obtain ⟨q, hq, h1, h2, h3, h4⟩ := ih p hp (by omega) (hs k hk p hp hlt hlt') (by linarith)
        exact ⟨q, hq, h1, h2, by linarith, by linarith⟩

/-! ### Scales -/

section scales
variable (s : Scales) (hR : 2 ≤ s.R) (hr : (s.R : ℝ) ≤ s.r (s.J + 1))
include hR hr

omit hr in
theorem r_succ (j : ℕ) : s.r j = s.R * s.r (j + 1) := by
  have : (0 : ℝ) < s.R := by exact_mod_cast (by omega : 0 < s.R)
  unfold Scales.r
  rw [pow_succ]
  field_simp

theorem r_ge (j : ℕ) (hj : j ≤ s.J + 1) : (s.R : ℝ) ≤ s.r j := by
  have h2 : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  induction n generalizing j with
  | zero => rw [← Nat.add_zero j, ← hn]; exact hr
  | succ n ih =>
    have := ih (j + 1) (by omega)
    rw [r_succ s hR j]
    nlinarith

theorem P_pos (j : ℕ) (hj : j ≤ s.J + 1) : 0 < s.P j := by
  have h2 : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  have h := r_ge s hR hr j hj
  have := Real.log_pos (by linarith : 1 < s.r j)
  have : 0 < s.r j := by linarith
  unfold Scales.P
  positivity

theorem P_succ (j : ℕ) (hj : j ≤ s.J) :
    s.R * s.P (j + 1) ≤ s.P j ∧ s.P j ≤ 2 * s.R * s.P (j + 1) := by
  have h2 : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  have h := r_ge s hR hr (j + 1) (by omega)
  have hpos : 0 < s.r (j + 1) := by linarith
  have hl : Real.log (s.r j) = Real.log s.R + Real.log (s.r (j + 1)) := by
    rw [r_succ s hR j, Real.log_mul (by linarith) hpos.ne']
  have h0 : 0 ≤ Real.log s.R := Real.log_nonneg (by linarith)
  have h1 : Real.log s.R ≤ Real.log (s.r (j + 1)) := Real.log_le_log (by linarith) h
  have hc : 0 ≤ 2 / Real.pi ^ 2 * (s.R * s.r (j + 1)) := by positivity
  unfold Scales.P
  rw [hl, r_succ s hR j]
  constructor
  · nlinarith [mul_nonneg hc h0]
  · nlinarith [mul_le_mul_of_nonneg_left h1 hc]

theorem P_pow (a n : ℕ) (h : a + n ≤ s.J + 1) : (s.R : ℝ) ^ n * s.P (a + n) ≤ s.P a := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := (P_succ s hR hr (a + n) (by omega)).1
    have h2 := ih (by omega)
    have h3 : (0 : ℝ) ≤ (s.R : ℝ) ^ n := by positivity
    calc (s.R : ℝ) ^ (n + 1) * s.P (a + (n + 1))
        = (s.R : ℝ) ^ n * (s.R * s.P (a + n + 1)) := by rw [← add_assoc]; ring
      _ ≤ (s.R : ℝ) ^ n * s.P (a + n) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ s.P a := h2

/-- One interval `(d, w)` pays at most `log (d / w) / g` levels. -/
theorem levels_le (d w : ℝ) (hw : 0 < w) (hd : w ≤ d) (L : Finset ℕ)
    (hL : ∀ j ∈ L, j ≤ s.J ∧ w ≤ s.P (j + 1) ∧ s.P j ≤ d) :
    s.g * (L.card : ℝ) ≤ Real.log (d / w) := by
  have h2 : (2 : ℝ) ≤ s.R := by exact_mod_cast hR
  rcases L.eq_empty_or_nonempty with rfl | hne
  · simpa using Real.log_nonneg ((one_le_div hw).2 hd)
  · have ha := hL _ (L.min'_mem hne)
    have hb := hL _ (L.max'_mem hne)
    set a := L.min' hne
    set b := L.max' hne
    have hab : a ≤ b := L.min'_le _ (L.max'_mem hne)
    have hcard : L.card ≤ b + 1 - a := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card fun j hj => Finset.mem_Icc.2 ⟨L.min'_le j hj, L.le_max' j hj⟩
    have hp := P_pow s hR hr a (b + 1 - a) (by omega)
    rw [show a + (b + 1 - a) = b + 1 by omega] at hp
    have hq : (s.R : ℝ) ^ L.card ≤ d / w := by
      rw [le_div_iff₀ hw]
      calc (s.R : ℝ) ^ L.card * w ≤ (s.R : ℝ) ^ (b + 1 - a) * s.P (b + 1) :=
            mul_le_mul (pow_le_pow_right₀ (by linarith) hcard) hb.2.1 hw.le (by positivity)
        _ ≤ d := hp.trans ha.2.2
    have := Real.log_le_log (by positivity) hq
    rw [Real.log_pow] at this
    unfold Scales.g
    linarith

end scales

/-- U11.3-DepthPacking, p.204, without hypotheses. -/
theorem U11_3_DepthPacking_of : CriticalFK.S21.U11_3_DepthPacking := by
  intro m R hR2
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * R + 4 := ⟨_, rfl⟩
  refine ⟨M, 2 * (M + m + 1), 1, by linarith, by linarith, one_pos, ?_⟩
  intro s x w requests hsR hr hw _ hreq hsep S
  have hR : 2 ≤ s.R := by omega
  rw [← hsR] at hr
  have hsR' : (s.R : ℝ) = R := by rw [hsR]
  have hM0 : 0 ≤ M := by linarith
  obtain ⟨hS1, hS2⟩ := retained_spec x w M hM0 (fun i => (hw i).1.le)
  change ∀ i ∈ S, ∀ k ∈ S, _ at hS1
  change ∀ i, ∃ k ∈ S, _ at hS2
  have hleft : ∀ i ∈ S, ∀ k ∈ S, x k < x i → M * w i < x i - x k ∧ M * w k < x i - x k := by
    intro i hi k hk hlt
    have hne : i ≠ k := by rintro rfl; exact lt_irrefl _ hlt
    have h1 := hS1 i hi k hk hne
    have h2 := hS1 k hk i hi hne.symm
    rw [abs_of_pos (by linarith)] at h1
    rw [abs_sub_comm, abs_of_pos (by linarith)] at h2
    exact ⟨h1, h2⟩
  have hM4 : ∀ i, 4 * w i ≤ M * w i := fun i =>
    mul_le_mul_of_nonneg_right (by linarith) (hw i).1.le
  have hgap : ∀ i ∈ S, 4 * w i ≤ precedingGap x S i := by
    intro i hi
    rcases gap_cases x S i with h | ⟨k, hk, hlt, h⟩
    · rw [h]; linarith [hM4 i, (hw i).2]
    · rw [h]; linarith [hM4 i, (hleft i hi k hk hlt).1]
  -- the payer of one request
  have hpay : ∀ j ≤ s.J, ∀ i ∈ requests j, ∃ p ∈ S, w p ≤ s.P (j + 1) ∧
      s.P j ≤ precedingGap x S p ∧ |x i - x p| ≤ (M + m) * s.P j := by
    intro j hj i hi
    have hP := P_pos s hR hr j (by omega)
    have hP' := P_pos s hR hr (j + 1) (by omega)
    obtain ⟨hs1, hs2⟩ := P_succ s hR hr j hj
    rw [hsR'] at hs1 hs2
    have hPP : s.P (j + 1) ≤ s.P j := by nlinarith
    obtain ⟨hwi, hxi⟩ := hreq j hj i hi
    obtain ⟨k, hk, hwk, hdk⟩ := hS2 i
    have hdk' : |x i - x k| ≤ M * s.P j :=
      hdk.trans (mul_le_mul_of_nonneg_left (hwi.trans hPP) hM0)
    have hdk2 := abs_le.1 hdk'
    have hmP : 0 ≤ (m : ℝ) * s.P j := by positivity
    have hMP : 0 ≤ M * s.P j := by positivity
    obtain ⟨p, hp, h1, h2, h3, h4⟩ := walk x w S (s.P j) (s.P (j + 1)) hP (by
      intro a ha b hb hlt hd
      have h := (hleft a ha b hb hlt).2
      by_contra hcon
      push Not at hcon
      have h5 : M * s.P (j + 1) ≤ M * w b := mul_le_mul_of_nonneg_left hcon.le hM0
      have h6 : 2 * R * s.P (j + 1) ≤ M * s.P (j + 1) :=
        mul_le_mul_of_nonneg_right (by linarith) hP'.le
      linarith) m k hk ((Finset.card_le_univ _).trans (by simp)) (hwk.trans hwi) (by
      nlinarith [hdk2.2])
    refine ⟨p, hp, h1, h2, abs_le.2 ⟨?_, ?_⟩⟩
    · nlinarith [hdk2.1]
    · nlinarith [hdk2.2]
  refine ⟨hgap, ?_, ?_, ?_⟩
  · intro i hi k hk hlt
    linarith [hM4 k, (hleft i hi k hk hlt).2]
  all_goals
    choose! pay hpS hpw hpg hpd using hpay
    have hinj : ∀ j ≤ s.J, Set.InjOn (pay j) (requests j : Set (Fin m)) := by
      intro j hj i hi k hk hik
      by_contra hne
      have hP := P_pos s hR hr j (by omega)
      have h1 := hsep j hj i hi k hk hne
      have h2 := hpd j hj i hi
      have h3 := hpd j hj k hk
      rw [← hik, abs_sub_comm] at h3
      have h4 := abs_sub_le (x i) (x (pay j i)) (x k)
      nlinarith
  · exact ⟨pay, fun j hj => ⟨hinj j hj, fun i hi =>
      ⟨hpS j hj i hi, hpw j hj i hi, hpg j hj i hi⟩⟩⟩
  · have hg : 0 ≤ s.g := Real.log_nonneg (by rw [hsR']; linarith)
    let Q : ℕ → Fin m → Prop := fun j p => w p ≤ s.P (j + 1) ∧ s.P j ≤ precedingGap x S p
    have hcount : ∑ j ∈ Finset.range (s.J + 1), (requests j).card ≤
        ∑ p ∈ S, ((Finset.range (s.J + 1)).filter fun j => Q j p).card := by
      calc ∑ j ∈ Finset.range (s.J + 1), (requests j).card
          ≤ ∑ j ∈ Finset.range (s.J + 1), (S.filter fun p => Q j p).card := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : j ≤ s.J := by have := Finset.mem_range.1 hj; omega
            exact Finset.card_le_card_of_injOn (pay j) (fun i hi => Finset.mem_coe.2
              (Finset.mem_filter.2 ⟨hpS j hj' i hi, hpw j hj' i hi, hpg j hj' i hi⟩)) (hinj j hj')
        _ = _ := by
            simp only [Finset.card_filter]
            exact Finset.sum_comm
    have hcount' : ∑ j ∈ Finset.range (s.J + 1), ((requests j).card : ℝ) ≤
        ∑ p ∈ S, (((Finset.range (s.J + 1)).filter fun j => Q j p).card : ℝ) := by
      exact_mod_cast hcount
    have hfin : s.g * ∑ p ∈ S, (((Finset.range (s.J + 1)).filter fun j => Q j p).card : ℝ) ≤
        ∑ p ∈ S, Real.log (precedingGap x S p / w p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      refine levels_le s hR hr _ _ (hw p).1 (by linarith [hgap p hp, (hw p).1]) _ ?_
      intro j hj
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hj
      exact ⟨by have := Finset.mem_range.1 h1; omega, h2, h3⟩
    have := mul_le_mul_of_nonneg_left hcount' hg
    linarith

end CriticalFK.P409
