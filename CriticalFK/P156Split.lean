import CriticalFK.P156Power

/-! L5.8a: the cost does not depend on the split, its sign just below two, and
the scaling to a general total length. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P156

variable {q : ℝ}

lemma contAt_ff (q : ℝ) {u : ℝ} (h0 : u ≠ 0) (h1 : -1 < u) : ContinuousAt (ff q) u := by
  have : 1 + u ≠ 0 := by linarith
  have h2 : u ^ 2 ≠ 0 := by positivity
  unfold ff
  fun_prop (disch := first | assumption | (left; assumption))

lemma contAt_cc (q : ℝ) {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : ContinuousAt (cc q) u := by
  have h3 : u ≠ 0 := h0.ne'
  have : (1 - u) ^ 2 ≠ 0 := by have : 0 < 1 - u := by linarith
                               positivity
  unfold cc
  fun_prop (disch := first | assumption | (left; assumption))

lemma side_deriv (h0 : -1 < q) (hq : q ≤ 0) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    HasDerivAt (side q) ((1 - l) ^ q / l ^ 2 + l ^ q / (1 - l) ^ 2) l := by
  have h1 : HasDerivAt (fun l => ∫ u in (0 : ℝ)..l, sig q u) (sig q l) l := by
    refine intervalIntegral.integral_hasDerivAt_right (sig_int h0 hq hl.le hl1)
      ((measurable_sig q).stronglyMeasurable.stronglyMeasurableAtFilter) ?_
    refine (contAt_ff q hl.ne' (by linarith)).add ?_
    exact ContinuousAt.comp (f := fun u : ℝ => -u) (g := ff q)
      (contAt_ff q (by simpa using hl.ne') (by linarith)) (by fun_prop)
  have h2 : HasDerivAt (fun l => ∫ u in Ioi l, ff q u) (-ff q l) l := by
    have hi : ∀ a b : ℝ, 0 < a → 0 < b → IntervalIntegrable (ff q) volume a b := fun a b ha hb =>
      ContinuousOn.intervalIntegrable fun u hu => by
        have : 0 < u := (lt_min ha hb).trans_le hu.1
        exact (contAt_ff q this.ne' (by linarith)).continuousWithinAt
    have hd : HasDerivAt (fun l => ∫ u in l..(1 : ℝ), ff q u) (-ff q l) l :=
      intervalIntegral.integral_hasDerivAt_left (hi l 1 hl one_pos)
        ((measurable_ff q).stronglyMeasurable.stronglyMeasurableAtFilter)
        (contAt_ff q hl.ne' (by linarith))
    refine (hd.add_const (∫ u in Ioi (1 : ℝ), ff q u)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hl hl1] with a ha
    exact (intervalIntegral.integral_interval_add_Ioi (ff_int hq ha.1) (ff_int hq one_pos)).symm
  have h3 : HasDerivAt (fun l : ℝ => 1 / l) (-(l ^ 2)⁻¹) l := by
    simpa only [one_div] using hasDerivAt_inv hl.ne'
  have h4 : HasDerivAt (fun l => ∫ u in (0 : ℝ)..l, cc q u) (cc q l) l :=
    intervalIntegral.integral_hasDerivAt_right (cc_int h0 hl.le hl1)
      ((measurable_cc q).stronglyMeasurable.stronglyMeasurableAtFilter) (contAt_cc q hl hl1)
  have h := ((h1.add h2).sub h3).add h4
  refine h.congr_deriv ?_
  unfold sig ff cc
  rw [neg_sq, ← sub_eq_add_neg]
  ring

/-- The drift constant. -/
def cd (q : ℝ) : ℝ := -side q (1 / 2)

theorem side_add (h0 : -1 < q) (hq : q ≤ 0) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    side q x + side q (1 - x) = -2 * cd q := by
  have hd : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => side q y + side q (1 - y)) 0 y := by
    intro y hy
    have h1 := side_deriv h0 hq hy.1 hy.2
    have h2 := (side_deriv h0 hq (l := 1 - y) (by linarith [hy.2]) (by linarith [hy.1])).comp y
      ((hasDerivAt_id y).const_sub 1)
    refine (h1.add h2).congr_deriv ?_
    rw [sub_sub_cancel]; ring
  have := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy => (hd y hy).differentiableAt.differentiableWithinAt)
    (fun y hy => (hd y hy).deriv) (x := x) (y := 1 / 2) ⟨hx, hx1⟩ (by norm_num)
  rw [this, cd, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]; ring

lemma cc_zero : ∫ u in (0 : ℝ)..1 / 2, cc 0 u = 1 := by
  have h : ∀ u ∈ uIcc (0 : ℝ) (1 / 2), HasDerivAt (fun u : ℝ => (1 - u)⁻¹) (cc 0 u) u := by
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    have h1 : 1 - u ≠ 0 := by linarith [hu.2]
    refine (((hasDerivAt_id u).const_sub 1).inv h1).congr_deriv ?_
    simp [cc]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (cc_int (by norm_num) (by norm_num) (by norm_num))]
  norm_num

theorem cd_zero : cd 0 = 1 := by
  have h1 : ∀ u, ff 0 u = 0 := fun u => by simp [ff]
  have h2 : ∀ u, sig 0 u = 0 := fun u => by simp [sig, h1]
  simp only [cd, side, h1, h2, cc_zero]
  norm_num

theorem cd_pos (h0 : -(1 / 20) < q) (hq : q ≤ 0) : 0 < cd q := by
  have h1' : -1 < q := by linarith
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) < 1 := by norm_num
  have a : (∫ u in (0 : ℝ)..1 / 2, sig q u) ≤ 1 / 2 * (4 * (-q)) := by
    have := intervalIntegral.integral_mono_on (g := fun _ => 4 * (-q)) hh (sig_int h1' hq hh hh1)
      (by simp) (fun u hu => (sig_le h1' hq hu.1 hu.2 hh1).trans (by
        rw [div_le_iff₀ (by norm_num)]; nlinarith))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  have b : (∫ u in Ioi (1 / 2 : ℝ), ff q u) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Ioi fun u hu => ?_
    have hu : (1 / 2 : ℝ) < u := hu
    exact div_nonpos_of_nonpos_of_nonneg (by
      linarith [Real.rpow_le_one_of_one_le_of_nonpos (x := 1 + u) (by linarith) hq]) (sq_nonneg _)
  have c : (∫ u in (0 : ℝ)..1 / 2, cc q u) ≤ 1 + 2 * (-q) * (4 * 2) := by
    have hi : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2) : ℝ)) volume 0 (1 / 2) :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have hc0 : IntervalIntegrable (cc 0) volume 0 (1 / 2) := cc_int (by norm_num) hh hh1
    have hle : ∀ u ∈ Icc (0 : ℝ) (1 / 2), cc q u ≤ cc 0 u + 2 * (-q) * 4 * u ^ (-(1 / 2) : ℝ) := by
      intro u hu
      have hs : (1 / 4 : ℝ) ≤ (1 - u) ^ 2 := by nlinarith [hu.1, hu.2]
      rcases hu.1.eq_or_lt with rfl | hu0
      · rcases eq_or_ne q 0 with rfl | hq0
        · simp
        · simp only [cc, Real.zero_rpow hq0, Real.rpow_zero]
          have : (0 : ℝ) ^ (-(1 / 2) : ℝ) = 0 := Real.zero_rpow (by norm_num)
          rw [this]; norm_num
      · have hr : 0 < u ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hu0 _
        have hb := bern (t := u ^ (1 / 2 : ℝ)) (a := 2 * (-q)) hr (by linarith) (by linarith)
        rw [← Real.rpow_mul hu0.le, ← Real.rpow_neg hu0.le,
          show 1 / 2 * -(2 * -q) = q by ring] at hb
        have hp : 0 < u ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hu0 _
        have hb' : u ^ q ≤ 1 + 2 * (-q) * u ^ (-(1 / 2) : ℝ) := by nlinarith
        have hs0 : 0 < (1 - u) ^ 2 := by linarith
        simp only [cc, Real.rpow_zero]
        have e1 : u ^ q / (1 - u) ^ 2 ≤ (1 + 2 * (-q) * u ^ (-(1 / 2) : ℝ)) / (1 - u) ^ 2 := by
          gcongr
        have e2 : 2 * (-q) * u ^ (-(1 / 2) : ℝ) / (1 - u) ^ 2 ≤ 2 * (-q) * 4 * u ^ (-(1 / 2) : ℝ) := by
          rw [div_le_iff₀ hs0]
          have : 0 ≤ 2 * (-q) * u ^ (-(1 / 2) : ℝ) := mul_nonneg (by linarith) hp.le
          nlinarith
        rw [add_div] at e1
        linarith
    have := intervalIntegral.integral_mono_on hh (cc_int h1' hh hh1)
      (hc0.add (hi.const_mul (2 * (-q) * 4))) hle
    rw [intervalIntegral.integral_add hc0 (hi.const_mul _), intervalIntegral.integral_const_mul,
      cc_zero, integral_rpow (Or.inl (by norm_num))] at this
    have hs : (1 / 2 : ℝ) ^ (-(1 / 2) + 1 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    have hz : (0 : ℝ) ^ (-(1 / 2) + 1 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [hz] at this
    have h2 : ((1 / 2 : ℝ) ^ (-(1 / 2) + 1 : ℝ) - 0) / (-(1 / 2) + 1) ≤ 2 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    nlinarith
  have hs : side q (1 / 2) ≤ 1 / 2 * (4 * (-q)) + 0 - 1 / (1 / 2) + (1 + 2 * (-q) * (4 * 2)) := by
    unfold side; linarith
  unfold cd
  nlinarith

lemma ff_scale {S : ℝ} (hS : 0 < S) (q : ℝ) {u : ℝ} (hu : 0 ≤ S + u) :
    ((S + u) ^ q - S ^ q) / u ^ 2 = S ^ (q - 2) * ff q (u / S) := by
  have h1 : S + u = S * (1 + u / S) := by field_simp
  have h2 : 0 ≤ 1 + u / S := by
    rw [h1] at hu; exact nonneg_of_mul_nonneg_right hu hS
  rw [h1, Real.mul_rpow hS.le h2, ff, Real.rpow_sub hS, Real.rpow_two]
  field_simp

lemma cc_scale {S : ℝ} (hS : 0 < S) (q : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ q / (S - u) ^ 2 = S ^ (q - 2) * cc q (u / S) := by
  have h1 : S - u = S * (1 - u / S) := by field_simp
  have h2 : u ^ q = S ^ q * (u / S) ^ q := by
    rw [← Real.mul_rpow hS.le (by positivity)]; congr 1; field_simp
  rw [h1, h2, cc, Real.rpow_sub hS, Real.rpow_two, mul_pow]
  field_simp

lemma int_scale {S : ℝ} (hS : 0 < S) (q : ℝ) {f g : ℝ → ℝ} {a b : ℝ}
    (h : ∀ u ∈ uIcc a b, f u = S ^ (q - 2) * g (u / S)) :
    (∫ u in a..b, f u) = S ^ (q - 1) * ∫ u in a / S..b / S, g u := by
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div _ hS.ne', smul_eq_mul, ← mul_assoc]
  congr 1
  rw [show q - 1 = q - 2 + 1 by ring, Real.rpow_add_one hS.ne']

end CriticalFK.P156
