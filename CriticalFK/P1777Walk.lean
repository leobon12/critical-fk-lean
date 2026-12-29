import CriticalFK.P1311Words

/-! P1777: a uniform word of signs takes no level often (exponential moments of a local time). -/
noncomputable section
open Finset Real MeasureTheory
open scoped ENNReal
open scoped Classical
namespace CriticalFK.P1777
open S03 P1311

/-- Number of prefixes among the first `m` (with the empty one and the one of length `m`) whose balance is `c`. -/
def visits {N : ℕ} (w : Fin N → Bool) (c : ℤ) (m : ℕ) : ℕ := ((range (m + 1)).filter fun p => pre w p = c).card

/-- One level is taken at least `d` times. -/
def LevBad (d : ℝ) {N : ℕ} (w : Fin N → Bool) : Prop := ∃ c, d ≤ (visits w c N : ℝ)

theorem visits_mono {N : ℕ} (w : Fin N → Bool) (c : ℤ) {m n : ℕ} (h : m ≤ n) : visits w c m ≤ visits w c n :=
  card_le_card (filter_subset_filter _ (range_subset_range.2 (by omega)))

theorem pre_succ {N : ℕ} (w : Fin N → Bool) {m : ℕ} (h : m < N) : pre w (m + 1) = pre w m + sg (w ⟨m, h⟩) := by
  unfold pre
  rw [sum_range_succ, dite_eq_left h]

theorem pre_bound {N : ℕ} (w : Fin N → Bool) : ∀ m : ℕ, |pre w m| ≤ m
  | 0 => by simp [pre]
  | m + 1 => by
    have h := pre_bound w m
    have h1 : |if h : m < N then sg (w ⟨m, h⟩) else 0| ≤ 1 := by
      split_ifs with h2
      · cases w ⟨m, h2⟩ <;> simp [sg]
      · simp
    unfold pre at h ⊢
    rw [sum_range_succ]
    push_cast
    exact (abs_add_le _ _).trans (add_le_add h h1)

/-- Change one letter. -/
def flip {N : ℕ} (i : Fin N) (w : Fin N → Bool) : Fin N → Bool := Function.update w i (!w i)

theorem flip_flip {N : ℕ} (i : Fin N) : Function.Involutive (flip i) := fun w => by
  simp [flip]

theorem pre_flip {N : ℕ} (i : Fin N) (w : Fin N → Bool) {m : ℕ} (hm : m ≤ i.val) : pre (flip i w) m = pre w m := by
  unfold pre
  refine sum_congr rfl fun j hj => ?_
  have h1 := mem_range.1 hj
  split_ifs with h
  · rw [flip, Function.update_of_ne]
    intro h2
    have := congrArg Fin.val h2
    simp only at this; omega
  · rfl

/-- One step away from, or from, the level. -/
theorem one_step (t : ℝ) (a : ℤ) :
    (exp (-t * |((a + 1 : ℤ) : ℝ)|) + exp (-t * |((a - 1 : ℤ) : ℝ)|)) * (if a = 0 then exp t * cosh t else 1) =
      2 * cosh t * exp (-t * |(a : ℝ)|) := by
  rcases lt_trichotomy a 0 with h | h | h
  · have h1 : (a : ℝ) + 1 ≤ 0 := by exact_mod_cast h
    rw [ite_eq_right h.ne]; push_cast
    rw [abs_of_nonpos h1, abs_of_nonpos (by linarith : (a : ℝ) - 1 ≤ 0), abs_of_nonpos (by linarith : (a : ℝ) ≤ 0),
      show -t * -((a : ℝ) + 1) = t + -t * -(a : ℝ) by ring, show -t * -((a : ℝ) - 1) = -t + -t * -(a : ℝ) by ring, exp_add, exp_add, cosh_eq]
    ring
  · subst h
    have h1 : exp (-t) * exp t = 1 := by rw [← exp_add]; simp
    simp only [ite_true]; norm_num
    linear_combination (2 * cosh t) * h1
  · have h1 : (1 : ℝ) ≤ a := by exact_mod_cast h
    rw [ite_eq_right h.ne']; push_cast
    rw [abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) + 1), abs_of_nonneg (by linarith : 0 ≤ (a : ℝ) - 1), abs_of_nonneg (by linarith : 0 ≤ (a : ℝ)),
      show -t * ((a : ℝ) + 1) = -t + -t * (a : ℝ) by ring, show -t * ((a : ℝ) - 1) = t + -t * (a : ℝ) by ring, exp_add, exp_add, cosh_eq]
    ring

/-- Visits before time `m`. -/
def early {N : ℕ} (w : Fin N → Bool) (c : ℤ) (m : ℕ) : ℕ := ((range m).filter fun p => pre w p = c).card

theorem early_succ {N : ℕ} (w : Fin N → Bool) (c : ℤ) (m : ℕ) : early w c (m + 1) = early w c m + if pre w m = c then 1 else 0 := by
  unfold early
  rw [range_add_one, filter_insert]
  split_ifs
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- The exponential moment of the local time. -/
theorem moment {N : ℕ} (c : ℤ) (t : ℝ) : ∀ {m : ℕ}, m ≤ N →
    ∑ w : Fin N → Bool, exp (-t * |((pre w m - c : ℤ) : ℝ)|) * (exp t * cosh t) ^ early w c m =
      2 ^ N * (cosh t ^ m * exp (-t * |((-c : ℤ) : ℝ)|))
  | 0, _ => by
    have h0 : ∀ w : Fin N → Bool, early w c 0 = 0 := fun _ => rfl
    simp [pre, h0]
  | m + 1, h => by
    have ih := moment c t (Nat.le_of_succ_le h)
    set i : Fin N := ⟨m, h⟩ with hi
    set G : (Fin N → Bool) → ℝ := fun w => exp (-t * |((pre w (m + 1) - c : ℤ) : ℝ)|) * (exp t * cosh t) ^ early w c (m + 1) with hG
    have h1 : ∑ w, G (flip i w) = ∑ w, G w := Equiv.sum_comp (flip_flip i).toPerm G
    have h2 : ∀ w, G w + G (flip i w) = 2 * cosh t * (exp (-t * |((pre w m - c : ℤ) : ℝ)|) * (exp t * cosh t) ^ early w c m) := by
      intro w
      have e1 : early (flip i w) c (m + 1) = early w c (m + 1) := by
        unfold early
        congr 1
        exact filter_congr fun p hp => by rw [pre_flip i w (by have := mem_range.1 hp; simp only [hi]; omega)]
      have e2 : pre (flip i w) (m + 1) = pre w m + sg (!w i) := by
        rw [pre_succ _ h, pre_flip i w le_rfl]; simp [flip, hi]
      have e3 : pre w (m + 1) = pre w m + sg (w i) := pre_succ w h
      have key := one_step t (pre w m - c)
      have e4 : (exp t * cosh t) ^ early w c (m + 1) = (exp t * cosh t) ^ early w c m * (if pre w m - c = 0 then exp t * cosh t else 1) := by
        rw [early_succ, pow_add]
        congr 1
        by_cases h0 : pre w m = c
        · simp [h0]
        · simp [h0, sub_eq_zero]
      simp only [hG]
      rw [e1, e2, e3, e4]
      have e5 : exp (-t * |((pre w m + sg (w i) - c : ℤ) : ℝ)|) + exp (-t * |((pre w m + sg (!w i) - c : ℤ) : ℝ)|) =
          exp (-t * |((pre w m - c + 1 : ℤ) : ℝ)|) + exp (-t * |((pre w m - c - 1 : ℤ) : ℝ)|) := by
        have a1 : pre w m + 1 - c = pre w m - c + 1 := by ring
        have a2 : pre w m + -1 - c = pre w m - c - 1 := by ring
        cases w i
        · rw [add_comm, show sg false = -1 from rfl, show sg (!false) = 1 from rfl, a1, a2]
        · rw [show sg true = 1 from rfl, show sg (!true) = -1 from rfl, a1, a2]
      rw [← add_mul, e5]
      linear_combination (exp t * cosh t) ^ early w c m * key
    have h3 : 2 * ∑ w, G w = ∑ w, (G w + G (flip i w)) := by rw [sum_add_distrib, h1]; ring
    rw [sum_congr rfl fun w _ => h2 w, ← mul_sum, ih] at h3
    rw [pow_succ]
    linarith

theorem last_visit {N : ℕ} (w : Fin N → Bool) (c : ℤ) (h : 0 < visits w c N) :
    ∃ m ≤ N, pre w m = c ∧ visits w c N = early w c m + 1 := by
  have hne := card_pos.1 h
  set m := ((range (N + 1)).filter fun p => pre w p = c).max' hne with hm
  obtain ⟨h1, h2⟩ := mem_filter.1 (max'_mem _ hne)
  rw [← hm] at h1 h2
  refine ⟨m, by have := mem_range.1 h1; omega, h2, ?_⟩
  have h3 : early w c (m + 1) = early w c m + 1 := by rw [early_succ, ite_eq_left h2]
  rw [← h3, visits, early]
  congr 1
  ext p
  simp only [mem_filter, mem_range]
  refine ⟨fun h4 => ⟨?_, h4.2⟩, fun h4 => ⟨by have := mem_range.1 h1; omega, h4.2⟩⟩
  have := le_max' ((range (N + 1)).filter fun p => pre w p = c) p (mem_filter.2 ⟨mem_range.2 h4.1, h4.2⟩)
  rw [← hm] at this; omega

/-- One level and one last visit. -/
theorem one_count {N m : ℕ} (hm : m ≤ N) (c : ℤ) {d t : ℝ} (ht : 0 ≤ t) :
    ((univ.filter fun w : Fin N → Bool => pre w m = c ∧ d ≤ (early w c m : ℝ) + 1).card : ℝ) ≤
      2 ^ N * exp (N * (t ^ 2 / 2) - t * (d - 1)) := by
  have hc : 1 ≤ cosh t := one_le_cosh t
  have h1 : ((univ.filter fun w : Fin N → Bool => pre w m = c ∧ d ≤ (early w c m : ℝ) + 1).card : ℝ) * exp (t * (d - 1)) ≤
      ∑ w : Fin N → Bool, exp (-t * |((pre w m - c : ℤ) : ℝ)|) * (exp t * cosh t) ^ early w c m := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun w hw => ?_).trans (sum_le_univ_sum_of_nonneg fun w => by positivity)
    obtain ⟨h2, h3⟩ := (mem_filter.1 hw).2
    rw [h2, sub_self]
    simp only [Int.cast_zero, abs_zero, mul_zero, exp_zero, one_mul]
    calc exp (t * (d - 1)) ≤ exp ((early w c m : ℝ) * t) := exp_le_exp.2 (by nlinarith)
      _ = exp t ^ early w c m := exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le (le_mul_of_one_le_right (exp_pos _).le hc) _
  rw [moment c t hm] at h1
  have h4 : cosh t ^ m * exp (-t * |((-c : ℤ) : ℝ)|) ≤ exp (N * (t ^ 2 / 2)) := by
    calc _ ≤ cosh t ^ m * 1 := mul_le_mul_of_nonneg_left (exp_le_one_iff.2 (by
            have := mul_nonneg ht (abs_nonneg ((-c : ℤ) : ℝ)); linarith)) (by positivity)
      _ ≤ cosh t ^ N := by rw [mul_one]; exact pow_le_pow_right₀ hc hm
      _ ≤ exp (t ^ 2 / 2) ^ N := pow_le_pow_left₀ (by linarith) (cosh_le_exp_half_sq t) _
      _ = _ := (exp_nat_mul _ _).symm
  rw [exp_sub, mul_div_assoc', le_div_iff₀ (exp_pos _)]
  exact h1.trans (mul_le_mul_of_nonneg_left h4 (by positivity))

/-- The number of words with a level taken often. -/
theorem lev_count {N : ℕ} (hN : 0 < N) {d : ℝ} (hd : 0 < d) :
    ((univ.filter fun w : Fin N → Bool => LevBad d w).card : ℝ) ≤ 2 ^ N * (6 * (N + 1) ^ 2 * exp (-(d ^ 2 / (4 * N)))) := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  by_cases hdN : (N : ℝ) + 1 < d
  · have h0 : (univ.filter fun w : Fin N → Bool => LevBad d w) = ∅ := by
      refine filter_eq_empty_iff.2 fun w _ ⟨c, h⟩ => ?_
      have h1 : visits w c N ≤ N + 1 := (card_filter_le _ _).trans_eq (card_range _)
      have h2 : (visits w c N : ℝ) ≤ N + 1 := by exact_mod_cast h1
      linarith
    rw [h0, card_empty, Nat.cast_zero]; positivity
  rw [not_lt] at hdN
  set t := d / (2 * N) with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one (by positivity)]; linarith
  have hexp : exp (N * (t ^ 2 / 2) - t * (d - 1)) ≤ 3 * exp (-(d ^ 2 / (4 * N))) := by
    have h1 : N * (t ^ 2 / 2) - t * d = -(3 / 2 * (d ^ 2 / (4 * N))) := by rw [ht]; field_simp; ring
    have h2 : 0 ≤ d ^ 2 / (4 * N) := by positivity
    calc _ ≤ exp (1 + -(d ^ 2 / (4 * N))) := exp_le_exp.2 (by nlinarith)
      _ = exp 1 * exp (-(d ^ 2 / (4 * N))) := exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [exp_one_lt_d9]) (exp_pos _).le
  have h1 : (univ.filter fun w : Fin N → Bool => LevBad d w) ⊆
      (range (N + 1) ×ˢ Icc (-(N : ℤ)) N).biUnion fun q => univ.filter fun w : Fin N → Bool => pre w q.1 = q.2 ∧ d ≤ (early w q.2 q.1 : ℝ) + 1 := by
    intro w hw
    obtain ⟨c, h⟩ := (mem_filter.1 hw).2
    obtain ⟨m, hm, h2, h3⟩ := last_visit w c (by exact_mod_cast hd.trans_le h)
    have h4 := abs_le.1 (pre_bound w m)
    refine mem_biUnion.2 ⟨(m, c), mem_product.2 ⟨mem_range.2 (by simp only; omega), mem_Icc.2 ⟨?_, ?_⟩⟩, mem_filter.2 ⟨mem_univ _, h2, ?_⟩⟩
    · simp only; omega
    · simp only; omega
    · rw [h3] at h; exact_mod_cast h
  have h2 : ((univ.filter fun w : Fin N → Bool => LevBad d w).card : ℝ) ≤
      ∑ q ∈ range (N + 1) ×ˢ Icc (-(N : ℤ)) N, ((univ.filter fun w : Fin N → Bool => pre w q.1 = q.2 ∧ d ≤ (early w q.2 q.1 : ℝ) + 1).card : ℝ) := by
    exact_mod_cast (card_le_card h1).trans card_biUnion_le
  refine h2.trans ((sum_le_sum fun q hq => (one_count (by have := mem_range.1 (mem_product.1 hq).1; omega) q.2 ht0).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))).trans ?_)
  rw [sum_const, card_product, card_range, Int.card_Icc, nsmul_eq_mul, show ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 by omega]
  push_cast
  have h3 : 0 < (2 : ℝ) ^ N * exp (-(d ^ 2 / (4 * N))) := by positivity
  nlinarith [mul_pos h3 (by linarith : (0 : ℝ) < N + 1)]

/-- The ring kernel times the proportion of bad words. -/
theorem kernel_lev {k l : ℕ} (hN : 0 < k + l) {d : ℝ} (hd : 0 < d) :
    ENNReal.ofReal (ringKernel k l) * ringWordLaw k l {w | LevBad d w.val} ≤
      ENNReal.ofReal (6 * (((k + l : ℕ) : ℝ) + 1) ^ 2 * exp (-(d ^ 2 / (4 * ((k + l : ℕ) : ℝ))))) := by
  set c := Fintype.card (RingWord k l) with hc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast P84.word_card_pos k l
  set b := (univ.filter fun w : RingWord k l => LevBad d w.val).card with hb
  have e1 : ringWordLaw k l {w | LevBad d w.val} = ENNReal.ofReal ((b : ℝ) / c) := by
    rw [ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
      sum_congr rfl fun w _ => Measure.dirac_apply' w (MeasurableSpace.measurableSet_top : MeasurableSet[⊤] {w : RingWord k l | LevBad d w.val})]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, sum_boole]
    rw [← hb, ← hc, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hc0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hk : ringKernel k l = c / 2 ^ (k + l) := by
    rw [hc, P161.card_ringWord, ringKernel, one_div, inv_pow, div_eq_mul_inv]
  rw [e1, ← ENNReal.ofReal_mul (by rw [hk]; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (b : ℝ) ≤ ((univ.filter fun w : Fin (k + l) → Bool => LevBad d w).card : ℝ) := by
    have : b ≤ (univ.filter fun w : Fin (k + l) → Bool => LevBad d w).card :=
      card_le_card_of_injOn Subtype.val (fun w hw => by
        have := (mem_filter.1 (mem_coe.1 hw)).2
        exact mem_coe.2 (mem_filter.2 ⟨mem_univ _, this⟩)) Subtype.val_injective.injOn
    exact_mod_cast this
  have h2 := h1.trans (lev_count hN hd)
  rw [hk, div_mul_div_comm, mul_comm (c : ℝ), mul_div_mul_right _ _ hc0.ne', div_le_iff₀ (by positivity)]
  linarith

end CriticalFK.P1777
