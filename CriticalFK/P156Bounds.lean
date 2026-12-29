import CriticalFK.P156Sums
import CriticalFK.P156Rates
import CriticalFK.P156Green

/-! The two identities and the bound for one corner path. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ} {p : ℝ}

/-- Mean offspring power, on the raw pair. -/
lemma offspring_mean (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (hr : ∀ᵐ v ∂Q, CornerRegular v) (hp : 0 < p) (b : Bool) :
    ∫⁻ v, offspringPower b p v ∂Q = ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), (if (w, s.toNNReal) ∈ Al z then
        Kf .left (sg b) p (z + w.val s.toNNReal) + Kf .right (sg b) p (z + w.val s.toNNReal) else 0) ∂volume ∂P := by
  rw [lintegral_congr_ae (hr.mono fun v hv => offspring_Js b p hv),
    lintegral_add_left (measurable_Js hp (abs_sg b) _), comp_power hP hz hQ hp (abs_sg b),
    comp_power hP hz hQ hp (abs_sg b), ← mul_add]
  congr 1
  have hm : ∀ a : Side, Measurable fun q : CadlagPath × ℝ => if (q.1, q.2.toNNReal) ∈ Al z then
      Kf a (sg b) p (z + q.1.val q.2.toNNReal) else 0 := fun a =>
    Measurable.ite (measurableSet_Al' z) ((measurable_Kf hp (abs_sg b) a).comp (measurable_eval z))
      measurable_const
  rw [← lintegral_add_left (hm .left).lintegral_prod_right']
  refine lintegral_congr fun w => ?_
  refine (lintegral_add_left ((hm .left).comp measurable_prodMk_left) _).symm.trans ?_
  refine lintegral_congr fun s => ?_
  simp only [Function.comp_apply]
  split_ifs
  · rfl
  · exact add_zero 0

/-- The time integral of the perimeter power, with the time axis written as in `corner_time`. -/
lemma integrated_eq (p : ℝ) (v : CornerPath) : integratedPower p v =
    ∫⁻ s in Ioi (0 : ℝ), if (s.toNNReal : ℝ≥0∞) < v.1 then
      ENNReal.ofReal (((v.2.val s.toNNReal).1 + (v.2.val s.toNNReal).2) ^ (p - 1)) else 0 := by
  unfold integratedPower
  have hm : MeasurableSet {t : ℝ | ENNReal.ofReal t < v.1} :=
    measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have e : {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < v.1} = {t : ℝ | ENNReal.ofReal t < v.1} ∩ Ici 0 := by
    ext t; exact and_comm
  rw [e, ← Measure.restrict_restrict hm, ← restrict_Ioi_eq_restrict_Ici, ← lintegral_indicator hm]
  refine lintegral_congr fun t => ?_
  rw [indicator_apply]; rfl

lemma measurable_integrated (p : ℝ) : Measurable (integratedPower p) := by
  have m1 : Measurable fun q : LifetimePath × ℝ => if (q.2.toNNReal : ℝ≥0∞) < q.1.1 then
      ENNReal.ofReal (((q.1.2.val q.2.toNNReal).1 + (q.1.2.val q.2.toNNReal).2) ^ (p - 1)) else 0 := by
    have me : Measurable fun q : LifetimePath × ℝ => q.1.2.val q.2.toNNReal :=
      measurable_cadlag_evaluation.comp ((measurable_snd.comp measurable_fst).prodMk
        (measurable_real_toNNReal.comp measurable_snd))
    refine Measurable.ite (measurableSet_lt ?_ (measurable_fst.comp measurable_fst))
      ((me.fst.add me.snd).pow_const _).ennreal_ofReal measurable_const
    exact measurable_coe_nnreal_ennreal.comp (measurable_real_toNNReal.comp measurable_snd)
  rw [funext (integrated_eq p)]
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ))) m1

lemma integrated_mean (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (p : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    c * ∫⁻ v, integratedPower p v ∂Q = ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), (if (w, s.toNNReal) ∈ Al z then
        ENNReal.ofReal (1 / ((z + w.val s.toNNReal).1 + (z + w.val s.toNNReal).2) ^ 2) *
          (c * ENNReal.ofReal (((z + w.val s.toNNReal).1 + (z + w.val s.toNNReal).2) ^ (p - 1))) else 0) ∂volume ∂P := by
  have h := corner_time hP hz hQ (Φ := fun x => c * ENNReal.ofReal ((x.1 + x.2) ^ (p - 1)))
    (by fun_prop) (volume.restrict (Ioi (0 : ℝ)))
  rw [← h, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun v => ?_
  rw [integrated_eq, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun s => ?_
  split_ifs
  · rfl
  · exact mul_zero c

/-- The exact cost of the upward jumps. -/
theorem positive_cost (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (hr : ∀ᵐ v ∂Q, CornerRegular v) (h1 : 1 < p) (h2 : p < 2) :
    ∫⁻ v, offspringPower true p v ∂Q =
      ENNReal.ofReal (betaCost p) * ∫⁻ v, integratedPower p v ∂Q := by
  rw [offspring_mean hP hz hQ hr (by linarith) true,
    integrated_mean hP hz hQ p _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun w => lintegral_congr fun s => ?_
  split_ifs with h
  · exact rate_pos h1 h2 (Al_quad h)
  · rfl

/-- The bound for the downward jumps and the time integral. -/
theorem negative_bound (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (hr : ∀ᵐ v ∂Q, CornerRegular v) (h1 : 1 < p) (h2 : p < 2)
    (hc : 0 ≤ cd (p - 2)) :
    (∫⁻ v, offspringPower false p v ∂Q) + ENNReal.ofReal (cd (p - 2)) * ∫⁻ v, integratedPower p v ∂Q ≤
      ENNReal.ofReal ((z.1 + z.2) ^ p) := by
  have hS : 0 < z.1 + z.2 := add_pos hz.1 hz.2
  have hp0 : 0 < p := by linarith
  rw [offspring_mean hP hz hQ hr hp0 false, integrated_mean hP hz hQ p _ ENNReal.ofReal_ne_top, ← mul_add]
  have hm : ∀ a : Side, Measurable fun q : CadlagPath × ℝ => Kf a (sg false) p (z + q.1.val q.2.toNNReal) :=
    fun a => (measurable_Kf hp0 (abs_sg false) a).comp (measurable_eval z)
  have hmA : Measurable fun q : CadlagPath × ℝ => if (q.1, q.2.toNNReal) ∈ Al z then
      Kf .left (sg false) p (z + q.1.val q.2.toNNReal) +
        Kf .right (sg false) p (z + q.1.val q.2.toNNReal) else 0 :=
    Measurable.ite (measurableSet_Al' z) ((hm .left).add (hm .right)) measurable_const
  rw [← lintegral_add_left hmA.lintegral_prod_right']
  have hg := green hP (q := p - 2) (by linarith) (by linarith) hc hz
  have e : ENNReal.ofReal ((z.1 + z.2) ^ p) =
      ENNReal.ofReal ((z.1 + z.2) ^ 2) * ENNReal.ofReal ((z.1 + z.2) ^ (p - 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub hS, Real.rpow_two]
    congr 1; field_simp
  rw [e]
  gcongr
  refine le_trans (le_of_eq (lintegral_congr_ae ?_)) hg
  filter_upwards [alive_iff' hP hz] with w hw
  refine (lintegral_add_left (hmA.comp measurable_prodMk_left) _).symm.trans ?_
  refine lintegral_congr fun s => ?_
  by_cases h : (w, s.toNNReal) ∈ Al z
  · have hx := Al_quad h
    simp only [Function.comp_apply, h, (hw _).2 h, ite_true]
    set x := z + w.val s.toNNReal
    have hSx : 0 < x.1 + x.2 := add_pos hx.1 hx.2
    have h5 : sg false = -1 := by simp [sg]
    rw [h5, rate_neg h1 hx, ← mul_add, ← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add
      (negRate_nonneg _ hx) (mul_nonneg hc (Real.rpow_nonneg hSx.le _)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have h6 := Lam_value (q := p - 2) (by linarith) (by linarith) hx
    rw [show p - 2 + 1 = p - 1 by ring] at h6
    rw [add_comm (negRate _ _), ← h6]; field_simp
  · simp only [Function.comp_apply, h, mt (hw _).1 h, ite_false, add_zero]

end CriticalFK.P156
