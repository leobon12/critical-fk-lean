import CriticalFK.P35Drift

/-! P35: the exact window identity for the drift `a > 0`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.S04B2 MoT.S24N8A MoT.Pf.S24_N7

/-- The average over the two halves, for the maximum `p.1` and the shift `p.2`. -/
def peakInt (G : C(ℝ, ℝ) → ℝ≥0) (a : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ :=
  ∫⁻ b, (G (shiftC p.2 (pth a (b, p.1))) : ℝ≥0∞) ∂twoSided

theorem measurable_peakArg (a : ℝ) : Measurable fun q : (ℝ × ℝ) × TwoSided => shiftC q.1.2 (pth a (q.2, q.1.1)) :=
  measurable_shift2.comp (((S24N8A.measurable_pth a).comp (measurable_snd.prodMk measurable_fst.fst)).prodMk measurable_fst.snd)

theorem measurable_peakInt {G : C(ℝ, ℝ) → ℝ≥0} (hG : Measurable fun X => (G X : ℝ≥0∞)) (a : ℝ) :
    Measurable (peakInt G a) :=
  Measurable.lintegral_prod_right' (f := fun q : (ℝ × ℝ) × TwoSided => (G (shiftC q.1.2 (pth a (q.2, q.1.1))) : ℝ≥0∞))
    (hG.comp (measurable_peakArg a))

theorem nu_side {a : ℝ} (ha : 0 < a) (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} (hG : Measurable fun X => (G X : ℝ≥0∞)) :
    ∫⁻ X, (under B).indicator (fun X => (G X : ℝ≥0∞)) X ∂nu a =
      ENNReal.ofReal a * ∫⁻ p, ENNReal.ofReal (Real.exp (-(a * p.1))) * peakInt G a p
        ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) := by
  have hI : Measurable ((under B).indicator fun X => (G X : ℝ≥0∞)) := hG.indicator (measurableSet_under B)
  have hF := hI.comp (measurable_sft a)
  have hpk := measurable_peakInt hG a
  have hz : ∀ᵐ b ∂twoSided, cp 2 a b.2.1 0 = 0 ∧ cp 2 a b.2.2 0 = 0 :=
    (ae_twoSided two_pos ha).mono fun b hb => ⟨hb.2.2.1, hb.2.2.2⟩
  have key : ∀ m s, ∫⁻ b, (under B).indicator (fun X => (G X : ℝ≥0∞)) (sft a ((b, m), s)) ∂twoSided =
      (Iio B).indicator (fun m => peakInt G a (m, s)) m := by
    intro m s
    by_cases hm : m < B
    · rw [indicator_of_mem (show m ∈ Iio B from hm)]
      refine lintegral_congr fun b => ?_
      exact indicator_of_mem (s := under B) (show sft a ((b, m), s) ∈ under B from fun t => (pth_le a (b, m) _).trans_lt hm) _
    · rw [indicator_of_notMem (show m ∉ Iio B from hm), ← lintegral_zero]
      refine lintegral_congr_ae ?_
      filter_upwards [hz] with b hb
      refine indicator_of_notMem (s := under B) (fun h => hm ?_) _
      have h1 := h (-s)
      have h2 : sft a ((b, m), s) (-s) = m := by
        change pth a (b, m) (-s + s) = m
        rw [pth_apply]
        simp [hb.1, hb.2]
      rwa [h2] at h1
  have hF2 : Measurable fun q : (TwoSided × ℝ) × ℝ => (under B).indicator (fun X => (G X : ℝ≥0∞)) (sft a q) := hF
  rw [nu, lintegral_map hI (measurable_sft a), lintegral_prod _ hF2.aemeasurable,
    lintegral_lintegral_swap (f := fun bm s => (under B).indicator (fun X => (G X : ℝ≥0∞)) (sft a (bm, s))) hF2.aemeasurable]
  have e1 : ∀ s, ∫⁻ bm, (under B).indicator (fun X => (G X : ℝ≥0∞)) (sft a (bm, s)) ∂excM 2 a =
      ∫⁻ m, (Iio B).indicator (fun m => peakInt G a (m, s)) m ∂maxInt 2 a := fun s => by
    have h : Measurable fun bm : TwoSided × ℝ => (under B).indicator (fun X => (G X : ℝ≥0∞)) (sft a (bm, s)) :=
      hF2.comp measurable_prodMk_right
    rw [excM, lintegral_prod_symm _ h.aemeasurable]
    exact lintegral_congr fun m => key m s
  simp only [e1]
  have h2 : Measurable fun q : ℝ × ℝ => (Iio B).indicator (fun m => peakInt G a (m, q.1)) q.2 := by
    have : (fun q : ℝ × ℝ => (Iio B).indicator (fun m => peakInt G a (m, q.1)) q.2) =
        {q : ℝ × ℝ | q.2 < B}.indicator fun q => peakInt G a (q.2, q.1) := by
      funext q
      by_cases h : q.2 < B
      · rw [indicator_of_mem (show q.2 ∈ Iio B from h), indicator_of_mem (show q ∈ {q : ℝ × ℝ | q.2 < B} from h)]
      · rw [indicator_of_notMem (show q.2 ∉ Iio B from h), indicator_of_notMem (show q ∉ {q : ℝ × ℝ | q.2 < B} from h)]
    rw [this]
    exact (hpk.comp measurable_swap).indicator (measurableSet_lt measurable_snd measurable_const)
  rw [lintegral_lintegral_swap (f := fun s m => (Iio B).indicator (fun m => peakInt G a (m, s)) m) h2.aemeasurable]
  have hR : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(a * p.1))) * peakInt G a p :=
    (by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Real.exp (-(a * p.1)))).mul hpk
  have hd : Measurable fun m : ℝ => ENNReal.ofReal (2 * a / 2 * Real.exp (-(2 * a / 2) * m)) := by fun_prop
  have hq : Measurable fun m : ℝ => ∫⁻ s, (Iio B).indicator (fun m => peakInt G a (m, s)) m :=
    (h2.comp measurable_swap).lintegral_prod_right'
  rw [maxInt, lintegral_withDensity_eq_lintegral_mul _ hd hq, lintegral_prod _ hR.aemeasurable,
    ← lintegral_const_mul _ hR.lintegral_prod_right', ← lintegral_indicator measurableSet_Iio]
  refine lintegral_congr fun m => ?_
  have hms : Measurable fun s => peakInt G a (m, s) := hpk.comp measurable_prodMk_left
  by_cases hm : m ∈ Iio B
  · rw [indicator_of_mem hm]
    simp only [Pi.mul_apply, indicator_of_mem hm]
    rw [lintegral_const_mul _ hms, show 2 * a / 2 = a by ring, neg_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha.le]
  · rw [indicator_of_notMem hm]
    simp only [Pi.mul_apply, indicator_of_notMem hm, lintegral_zero, mul_zero]

theorem mp_negW2 : MeasurePreserving (fun z : HalfPath × HalfPath => (-z.1, -z.2)) W2 W2 := by
  have h : MeasurePreserving (fun w : HalfPath => -w) MoT.wiener MoT.wiener := by
    have := MoT.S04B2.mp_neg
    rwa [← wiener_eq] at this
  exact h.prod h

theorem lift_side {a : ℝ} (ha : 0 < a) (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) :
    ∫⁻ X, (under B).indicator (fun X => (G X : ℝ≥0∞)) X ∂liftLaw a =
      ENNReal.ofReal a * ∫⁻ q, windowInt G S B a q ∂((volume : Measure ℝ).prod W2) := by
  have hI : Measurable ((under B).indicator fun X => (G X : ℝ≥0∞)) := hG.meas.indicator (measurableSet_under B)
  have hD (y : ℝ) : Measurable fun z : HalfPath × HalfPath => depth B (lin 2 a y z.1, lin 2 a y z.2) :=
    (measurable_depth B).comp (((measurable_lin_right 2 a y).comp measurable_fst).prodMk
      ((measurable_lin_right 2 a y).comp measurable_snd))
  have e1 : ∀ c, ∫⁻ ω, (under B).indicator (fun X => (G X : ℝ≥0∞)) (chi (tri a) (c, ω)) ∂muW =
      ∫⁻ z, (under B).indicator (fun X => (G X : ℝ≥0∞)) (depth B (lin 2 a (B - c) z.1, lin 2 a (B - c) z.2)) ∂W2 := by
    intro c
    have hc : Measurable fun ω : C(ℝ, ℝ) => (under B).indicator (fun X => (G X : ℝ≥0∞)) (chi (tri a) (c, ω)) :=
      (hI.comp (meas_chi _)).comp measurable_prodMk_left
    have hcm : Measurable fun z : HalfPath × HalfPath =>
        (under B).indicator (fun X => (G X : ℝ≥0∞)) (depth B (lin 2 a (B - c) z.1, lin 2 a (B - c) z.2)) := hI.comp (hD (B - c))
    rw [muW, lintegral_map hc meas_gc, ← mp_negW2.lintegral_comp hcm]
    refine lintegral_congr_ae ?_
    filter_upwards [W2_zero] with z hz
    congr 1
    ext t
    change c + √2 * gc z t + -(a * |t|) = depth B (lin 2 a (B - c) (-z.1), lin 2 a (B - c) (-z.2)) t
    rw [gc_apply (hz.1.trans hz.2.symm)]
    rcases le_total 0 t with ht | ht
    · rw [depth_right B _ ht, abs_of_nonneg ht, val, if_pos ht]
      change _ = B - (B - c + √2 * -(z.1 t.toNNReal) + a * (t.toNNReal : ℝ))
      rw [Real.coe_toNNReal _ ht]; ring
    · have h0 : (lin 2 a (B - c) (-z.1)) 0 = (lin 2 a (B - c) (-z.2)) 0 := by simp [lin, hz.1, hz.2]
      have hv : val t z = z.2 (-t).toNNReal := by
        unfold val
        split_ifs with h
        · have : t = 0 := le_antisymm ht h
          subst this; simp [hz.1, hz.2]
        · rfl
      rw [depth_left B (z := (lin 2 a (B - c) (-z.1), lin 2 a (B - c) (-z.2))) h0 ht, abs_of_nonpos ht, hv]
      change _ = B - (B - c + √2 * -(z.2 (-t).toNNReal) + a * ((-t).toNNReal : ℝ))
      rw [Real.coe_toNNReal _ (neg_nonneg.2 ht)]; ring
  have hF : Measurable fun q : ℝ × C(ℝ, ℝ) => (under B).indicator (fun X => (G X : ℝ≥0∞)) (chi (tri a) q) := hI.comp (meas_chi (tri a))
  have hw := measurable_windowInt hG.meas S B a
  have he : Measurable fun u : ℝ => ENNReal.ofReal (a⁻¹ * Real.exp (-(a * u))) := by fun_prop
  have hin : Measurable fun c : ℝ => ∫⁻ ω, (under B).indicator (fun X => (G X : ℝ≥0∞)) (chi (tri a) (c, ω)) ∂muW :=
    hF.lintegral_prod_right'
  rw [liftLaw_eq, lintegral_map hI (meas_chi _), lintegral_prod _ hF.aemeasurable]
  rw [expLift, lintegral_withDensity_eq_lintegral_mul _ he hin, lintegral_prod _ hw.aemeasurable,
    ← lintegral_const_mul _ hw.lintegral_prod_right', ← lintegral_sub_left_eq_self _ B]
  refine lintegral_congr fun y => ?_
  have hm2 : Measurable fun z : HalfPath × HalfPath => side a y S z.1 * side a y S z.2 *
      (G (depth B (lin 2 a y z.1, lin 2 a y z.2)) : ℝ≥0∞) := by
    have hs : Measurable (side a y S) := (measurable_side a S).comp (measurable_const.prodMk measurable_id)
    exact ((hs.comp measurable_fst).mul (hs.comp measurable_snd)).mul (hG.meas.comp (hD y))
  simp only [Pi.mul_apply]
  rw [e1, sub_sub_cancel, survive2 ha B y hG]
  have hwin (z : HalfPath × HalfPath) : windowInt G S B a (y, z) = ENNReal.ofReal (Real.exp (-(a * (B - y)))) *
      (side a y S z.1 * side a y S z.2 * (G (depth B (lin 2 a y z.1, lin 2 a y z.2)) : ℝ≥0∞)) := rfl
  simp only [hwin]
  rw [lintegral_const_mul _ hm2, ENNReal.ofReal_mul (inv_nonneg.2 ha.le)]
  have hc : ENNReal.ofReal a⁻¹ * ENNReal.ofReal a = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one]
  set I := ∫⁻ z, side a y S z.1 * side a y S z.2 * (G (depth B (lin 2 a y z.1, lin 2 a y z.2)) : ℝ≥0∞) ∂W2
  set E := ENNReal.ofReal (Real.exp (-(a * (B - y))))
  calc ENNReal.ofReal a⁻¹ * E * (ENNReal.ofReal a * (ENNReal.ofReal a * I)) =
        (ENNReal.ofReal a⁻¹ * ENNReal.ofReal a) * (ENNReal.ofReal a * (E * I)) := by ring
    _ = _ := by rw [hc, one_mul]

/-- **The window identity for the drift `a`.** -/
theorem drift_identity {a : ℝ} (ha : 0 < a) (B : ℝ) {G : C(ℝ, ℝ) → ℝ≥0} {S : ℝ≥0} {L : ℝ} {C : ℝ≥0} (hG : IsTest G S L C) :
    ∫⁻ p, ENNReal.ofReal (Real.exp (-(a * p.1))) * peakInt G a p ∂((volume.restrict (Iio B)).prod (volume : Measure ℝ)) =
      ∫⁻ q, windowInt G S B a q ∂((volume : Measure ℝ).prod W2) := by
  have h := nu_side ha B hG.meas
  rw [nu_eq ha, lift_side ha B hG] at h
  exact ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top).1 h).symm

end CriticalFK.P35
