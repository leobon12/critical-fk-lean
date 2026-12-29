import CriticalFK.P161Words
import CriticalFK.P73RingCount

/-! Uniform correspondence of ranks in a uniform central ring word. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Classical Topology
namespace CriticalFK.P161

lemma rank_add {k l : ℕ} (w : S03.RingWord k l) (i : Fin (k + l)) :
    S03.wordRank w i true + S03.wordRank w i false = i.val := by
  unfold S03.wordRank
  rw [← Finset.card_union_of_disjoint]
  · have h : (Finset.univ.filter (fun j : Fin (k + l) => j.val < i.val ∧ w.val j = true) ∪
        Finset.univ.filter (fun j : Fin (k + l) => j.val < i.val ∧ w.val j = false)) =
        Finset.Iio i := by
      ext j; cases h : w.val j <;> simp [h]
    rw [h, Fin.card_Iio]
  · rw [Finset.disjoint_filter]
    rintro j - ⟨-, h1⟩ ⟨-, h2⟩
    rw [h1] at h2; exact absurd h2 (by simp)

lemma wordW_ring {k l : ℕ} (p q : ℝ) (w : S03.RingWord k l) :
    wordW p q w.val = p ^ k * q ^ l := by
  have h1 := w.property
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + l))))
    (fun i => w.val i = true)
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  rw [wordW, Finset.prod_ite, Finset.prod_const, Finset.prod_const, h1]
  congr 2
  omega

lemma card_ringWord (k l : ℕ) : Fintype.card (S03.RingWord k l) = (k + l).choose k := by
  have h := P73.card_boolWords (Fin (k + l)) k
  rw [Fintype.card_fin, Nat.card_eq_fintype_card] at h
  rw [← h]

/-- The two normalized ranks differ exactly by a multiple of the centred true rank. -/
lemma rank_centred {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (w : S03.RingWord k l)
    (i : Fin (k + l)) {ε : ℝ}
    (h : |(S03.wordRank w i true : ℝ) / k - (S03.wordRank w i false : ℝ) / l| > ε) :
    ε * (k * l / (k + l)) < |(rankT w.val i.val : ℝ) - i.val * (k / (k + l))| := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hr : (S03.wordRank w i true : ℝ) + S03.wordRank w i false = i.val := by
    exact_mod_cast rank_add w i
  have ha : (S03.wordRank w i true : ℝ) = rankT w.val i.val := rfl
  have hm : (0 : ℝ) < k * l / (k + l) := by positivity
  have e : (rankT w.val i.val : ℝ) - i.val * (k / (k + l)) =
      ((S03.wordRank w i true : ℝ) / k - (S03.wordRank w i false : ℝ) / l) *
        (k * l / (k + l)) := by
    rw [← ha, ← hr]; field_simp; ring
  rw [e, abs_mul, abs_of_pos hm]
  exact mul_lt_mul_of_pos_right h hm

lemma exp_two_sided' {t a x : ℝ} (ht : 0 ≤ t) (h : a < |x|) :
    1 ≤ Real.exp (-(t * a)) * (Real.exp (t * x) + Real.exp (-t * x)) := by
  rcases lt_abs.mp h with h | h
  · have : 1 ≤ Real.exp (-(t * a)) * Real.exp (t * x) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have h2 := mul_pos (Real.exp_pos (-(t * a))) (Real.exp_pos (-t * x))
    rw [mul_add]; linarith
  · have : 1 ≤ Real.exp (-(t * a)) * Real.exp (-t * x) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
    have h2 := mul_pos (Real.exp_pos (-(t * a))) (Real.exp_pos (t * x))
    rw [mul_add]; linarith

def badWords (k l : ℕ) (ε : ℝ) : Set (S03.RingWord k l) :=
  {w | ∃ i : Fin (k + l),
    |(S03.wordRank w i true : ℝ) / k - (S03.wordRank w i false : ℝ) / l| > ε}

/-- Weight of the bad words under independent letters. -/
lemma bad_weight {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {ε t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    ((Finset.univ.filter (· ∈ badWords k l ε)).card : ℝ) *
      ((k / (k + l) : ℝ) ^ k * (l / (k + l) : ℝ) ^ l) ≤
      (k + l) * (2 * Real.exp (t ^ 2 * (k + l) - t * (ε * (k * l / (k + l))))) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  set p : ℝ := k / (k + l) with hp
  set q : ℝ := l / (k + l) with hq
  set a : ℝ := ε * (k * l / (k + l)) with ha
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by rw [hp, hq]; field_simp
  have hW : ∀ w : Fin (k + l) → Bool, 0 ≤ wordW p q w := fun w =>
    Finset.prod_nonneg fun j _ => by split_ifs <;> assumption
  let G : (Fin (k + l) → Bool) → ℝ := fun w => ∑ i : Fin (k + l), wordW p q w *
    (Real.exp (-(t * a)) * (Real.exp (t * ((rankT w i.val : ℝ) - i.val * p)) +
      Real.exp (-t * ((rankT w i.val : ℝ) - i.val * p))))
  have hG0 : ∀ w, 0 ≤ G w := fun w => Finset.sum_nonneg fun i _ =>
    mul_nonneg (hW w) (by positivity)
  have h1 : ((Finset.univ.filter (· ∈ badWords k l ε)).card : ℝ) * (p ^ k * q ^ l) ≤
      ∑ w : S03.RingWord k l, G w.val := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun w hw => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hG0 _)
    obtain ⟨i, hi⟩ := (Finset.mem_filter.mp hw).2
    have h2 := exp_two_sided' ht0 (rank_centred hk hl w i hi)
    rw [← wordW_ring p q w]
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin (k + l) => wordW p q w.val *
      (Real.exp (-(t * a)) * (Real.exp (t * ((rankT w.val i.val : ℝ) - i.val * p)) +
      Real.exp (-t * ((rankT w.val i.val : ℝ) - i.val * p)))))
      (fun i _ => mul_nonneg (hW _) (by positivity)) (Finset.mem_univ i))
    exact le_mul_of_one_le_right (hW _) h2
  have h2 : ∑ w : S03.RingWord k l, G w.val ≤ ∑ w : Fin (k + l) → Bool, G w := by
    have := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin (k + l) → Bool)))
      (p := fun w => (Finset.univ.filter (fun i => w i = true)).card = k) G
    rw [Finset.subtype_univ] at this
    rw [this]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ => hG0 _
  refine (h1.trans h2).trans ?_
  rw [Finset.sum_comm]
  have h3 : ∀ i ∈ (Finset.univ : Finset (Fin (k + l))), ∑ w : Fin (k + l) → Bool, wordW p q w *
      (Real.exp (-(t * a)) * (Real.exp (t * ((rankT w i.val : ℝ) - i.val * p)) +
        Real.exp (-t * ((rankT w i.val : ℝ) - i.val * p)))) ≤
      2 * Real.exp (t ^ 2 * (k + l) - t * a) := by
    intro i _
    have m1 := rank_mgf (t := t) hp0 hq0 hpq (abs_le.mpr ⟨by linarith, ht⟩) i.val i.isLt.le
    have m2 := rank_mgf (t := -t) hp0 hq0 hpq (abs_le.mpr ⟨by linarith, by linarith⟩)
      i.val i.isLt.le
    rw [neg_sq] at m2
    push_cast at m1 m2
    have e : ∀ w : Fin (k + l) → Bool, wordW p q w *
      (Real.exp (-(t * a)) * (Real.exp (t * ((rankT w i.val : ℝ) - i.val * p)) +
        Real.exp (-t * ((rankT w i.val : ℝ) - i.val * p)))) =
      Real.exp (-(t * a)) * (wordW p q w * Real.exp (t * ((rankT w i.val : ℝ) - i.val * p)) +
        wordW p q w * Real.exp (-t * ((rankT w i.val : ℝ) - i.val * p))) := fun w => by ring
    simp_rw [e]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    calc _ ≤ Real.exp (-(t * a)) *
          (Real.exp (t ^ 2 * (k + l)) + Real.exp (t ^ 2 * (k + l))) := by gcongr
      _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add]; ring
  refine (Finset.sum_le_card_nsmul _ _ _ h3).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

lemma mode_real {k l : ℕ} (hk : 0 < k) :
    1 ≤ ((k : ℝ) + l + 1) * ((k + l).choose k * ((k / (k + l) : ℝ) ^ k * (l / (k + l) : ℝ) ^ l)) := by
  have h : ((k : ℝ) + l) ^ (k + l) ≤ (k + l + 1) * ((k + l).choose k * ((k : ℝ) ^ k * (l : ℝ) ^ l)) := by
    exact_mod_cast binomial_mode k l
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < ((k : ℝ) + l) ^ (k + l) := by positivity
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, ← mul_div_assoc, ← mul_div_assoc,
    le_div_iff₀ hN, one_mul]
  exact h

lemma ringWordLaw_apply (k l : ℕ) (S : Set (S03.RingWord k l)) :
    S03.ringWordLaw k l S = ENNReal.ofReal
      (((Finset.univ.filter (· ∈ S)).card : ℝ) / (k + l).choose k) := by
  have hpos : (0 : ℝ) < (k + l).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k l)
  rw [S03.ringWordLaw, Measure.smul_apply, Measure.finsetSum_apply, card_ringWord]
  have h : ∀ w : S03.RingWord k l, Measure.dirac w S = if w ∈ S then 1 else 0 := by
    intro w
    rw [Measure.dirac_apply' _ (by trivial)]
    by_cases hw : w ∈ S <;> simp [hw]
  simp_rw [h]
  rw [Finset.sum_boole, smul_eq_mul, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
    ENNReal.ofReal_natCast, ENNReal.div_eq_inv_mul]

lemma badWords_bound {k l : ℕ} (hk : 0 < k) (hl : 0 < l) {ε t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1) :
    S03.ringWordLaw k l (badWords k l ε) ≤ ENNReal.ofReal
      (((k : ℝ) + l + 1) * ((k + l) *
        (2 * Real.exp (t ^ 2 * (k + l) - t * (ε * (k * l / (k + l))))))) := by
  rw [ringWordLaw_apply]
  apply ENNReal.ofReal_le_ofReal
  have hpos : (0 : ℝ) < (k + l).choose k := by
    exact_mod_cast Nat.choose_pos (Nat.le_add_right k l)
  have h1 := bad_weight hk hl (ε := ε) ht0 ht
  have h2 := mode_real (l := l) hk
  set n : ℝ := ((Finset.univ.filter (· ∈ badWords k l ε)).card : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set W : ℝ := (k / (k + l) : ℝ) ^ k * (l / (k + l) : ℝ) ^ l
  rw [div_le_iff₀ hpos]
  calc n ≤ n * (((k : ℝ) + l + 1) * ((k + l).choose k * W)) := le_mul_of_one_le_right hn0 h2
    _ = ((k : ℝ) + l + 1) * (n * W) * (k + l).choose k := by ring
    _ ≤ _ := by gcongr

/-- Uniform cyclic matching of the two label circles in a central ring. -/
theorem ring_words_tendsto (k l : ℕ → ℕ) (hk : Tendsto k atTop atTop) (hl : Tendsto l atTop atTop)
    (hkl : Tendsto (fun n => (l n : ℝ) / k n) atTop (𝓝 1)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => S03.ringWordLaw (k n) (l n) (badWords (k n) (l n) ε)) atTop (𝓝 0) := by
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  set c : ℝ := e ^ 2 / 100 with hc
  have hc0 : 0 < c := by positivity
  have hN : Tendsto (fun n => k n + l n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right _ _) hk
  have hlim : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (N * (2 * Real.exp (-c * N)))) atTop (𝓝 0) := by
    have hr : |Real.exp (-c)| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith
    have h1 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 hr
    have h2 := tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hr
    have h3 := (h1.add h2).const_mul 2
    rw [add_zero, mul_zero] at h3
    refine h3.congr fun N => ?_
    rw [mul_comm (-c), Real.exp_nat_mul]; ring
  have h0 := ENNReal.tendsto_ofReal (hlim.comp hN)
  rw [ENNReal.ofReal_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hk.eventually_gt_atTop 0, hl.eventually_gt_atTop 0,
    hkl.eventually (Icc_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))]
    with n h1 h2 h3
  have hk0 : (0 : ℝ) < k n := by exact_mod_cast h1
  have hl0 : (0 : ℝ) < l n := by exact_mod_cast h2
  have h4 : (1 / 2 : ℝ) * k n ≤ l n := (le_div_iff₀ hk0).mp h3.1
  have h5 : (l n : ℝ) ≤ 2 * k n := (div_le_iff₀ hk0).mp h3.2
  have hm : ((k n : ℝ) + l n) / 5 ≤ k n * l n / (k n + l n) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr h4) (sub_nonneg.mpr h5)]
  have hsub : badWords (k n) (l n) ε ⊆ badWords (k n) (l n) e := by
    rintro w ⟨i, hi⟩
    exact ⟨i, lt_of_le_of_lt (min_le_left _ _) hi⟩
  refine (measure_mono hsub).trans ((badWords_bound h1 h2 (ε := e) (t := e / 10)
    (by positivity) (by linarith)).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  simp only [Function.comp_apply]
  push_cast
  gcongr
  have h6 := mul_le_mul_of_nonneg_left hm (show 0 ≤ e / 10 * e by positivity)
  rw [hc]
  nlinarith

end CriticalFK.P161
