import CriticalFK.P620Plan
import CriticalFK.P772Scale
import CriticalFK.P772Ext

/-! P772: Bessel scaling of the two radial extremes (`P620.Gap1`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical Pointwise
namespace CriticalFK.P772
open S01 S08

theorem extreme_scl {p : ℝ} (hp : 0 < p) (b : Bool) (T w : ℝ) (ω : ShapeSample) :
    p * radialExtreme b 2 (T / p ^ 2) w ω =
      ext b (radialDeficit 0 (sclShape p ω)) T (p ^ 2 * w) := by
  have h2 : 0 < p ^ 2 := by positivity
  have hd : drift 2 = 0 := by norm_num [drift]
  have hi : radialDeficit 0 (sclShape p ω) '' Icc (T - p ^ 2 * w) (T + p ^ 2 * w) =
      p • (radialDeficit 0 ω '' Icc (T / p ^ 2 - w) (T / p ^ 2 + w)) := by
    have hI : Icc (T - p ^ 2 * w) (T + p ^ 2 * w) =
        (fun s => p ^ 2 * s) '' Icc (T / p ^ 2 - w) (T / p ^ 2 + w) := by
      rw [Set.image_mul_left_Icc' h2]
      congr 1 <;> field_simp
    rw [hI, image_image, ← image_smul, image_image]
    exact image_congr fun s _ => radial_scl hp ω s
  unfold radialExtreme ext
  rw [hd, hi]
  cases b
  · simp [Real.sInf_smul_of_nonneg hp.le]
  · simp [Real.sSup_smul_of_nonneg hp.le]

/-! ## The limit -/

/-- The integrand after scaling. -/
def test (b : Bool) (p T : ℝ) (x : ShapeSample × ChainShape) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-ext b (radialDeficit 0 x.1) T (p ^ 2 * x.2.2.1)))

theorem radial_nonneg (ω : ShapeSample) (s : ℝ) : 0 ≤ radialDeficit 0 ω s := by
  unfold radialDeficit condPos
  split_ifs <;> exact Real.sqrt_nonneg _

/-- Continuous radial path and nonnegative span. -/
theorem good_ae (h : S49.E4_chain) : ∀ᵐ x ∂palmShapeInput S49.whole,
    Continuous (radialDeficit 0 x.1) ∧ 0 ≤ x.2.2.1 := by
  have := h.1
  unfold palmShapeInput
  exact (Measure.quasiMeasurePreserving_fst.ae
      (P44.radial_starts_ae.mono fun ω hω => (P44.radial_continuous hω 0).1)).and
    (Measure.quasiMeasurePreserving_snd.ae (h.2.2.2.1.mono fun _ ha => ha.1))

theorem aemeasurable_test (h : S49.E4_chain) (b : Bool) (p T : ℝ) :
    AEMeasurable (test b p T) (palmShapeInput S49.whole) := by
  obtain ⟨S, hSc, hS⟩ := TopologicalSpace.exists_countable_dense (Icc (-1 : ℝ) 1)
  have : Countable S := hSc.to_subtype
  have hm (r : S) : Measurable fun x : ShapeSample × ChainShape =>
      radialDeficit 0 x.1 (T + (r : Icc (-1 : ℝ) 1) * (p ^ 2 * x.2.2.1)) :=
    P44.measurable_radialDeficit.comp (measurable_const.prodMk (measurable_fst.prodMk
      (((measurable_snd.snd.fst.const_mul (p ^ 2)).const_mul _).const_add T)))
  refine ⟨fun x => ENNReal.ofReal (Real.exp (-(if b then
      ⨆ r : S, radialDeficit 0 x.1 (T + (r : Icc (-1 : ℝ) 1) * (p ^ 2 * x.2.2.1))
      else ⨅ r : S, radialDeficit 0 x.1 (T + (r : Icc (-1 : ℝ) 1) * (p ^ 2 * x.2.2.1))))), ?_, ?_⟩
  · cases b
    · simpa using (Measurable.iInf hm).neg.exp.ennreal_ofReal
    · simpa using (Measurable.iSup hm).neg.exp.ennreal_ofReal
  · filter_upwards [good_ae h] with x hx
    unfold test
    rw [ext_eq b hx.1 T (mul_nonneg (sq_nonneg p) hx.2) hS]

theorem radialMoment_eq (h : S49.E4_chain) (b : Bool) {p : ℝ} (hp : 0 < p) (T : ℝ) :
    P620.radialMoment b p T = ∫⁻ x, test b p T x ∂palmShapeInput S49.whole := by
  have := h.1
  have hP : MeasurePreserving (Prod.map (sclShape p) id) (palmShapeInput S49.whole)
      (palmShapeInput S49.whole) :=
    (sclShape_preserving hp).prod (MeasurePreserving.id _)
  have hm : AEMeasurable (test b p T)
      ((palmShapeInput S49.whole).map (Prod.map (sclShape p) id)) := by
    rw [hP.map_eq]; exact aemeasurable_test h b p T
  conv_rhs => rw [← hP.map_eq, lintegral_map' hm hP.aemeasurable]
  unfold P620.radialMoment test
  refine lintegral_congr fun x => ?_
  rw [neg_mul, extreme_scl hp]
  rfl

theorem Gap1_of : P620.Gap1 := by
  intro h b T _
  have := h.1
  have : IsProbabilityMeasure (palmShapeInput S49.whole) := by unfold palmShapeInput; infer_instance
  have hr : Measurable fun ω : ShapeSample => Real.exp (-radialDeficit 0 ω T) :=
    (P44.measurable_radialDeficit.comp
      (measurable_const.prodMk (measurable_id.prodMk measurable_const))).neg.exp
  have hb (ω : ShapeSample) : Real.exp (-radialDeficit 0 ω T) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (radial_nonneg ω T))
  have hlim : ∫⁻ x, ENNReal.ofReal (Real.exp (-radialDeficit 0 x.1 T)) ∂palmShapeInput S49.whole =
      ENNReal.ofReal (greenIntegrand T) := by
    have hf : MeasurePreserving Prod.fst (palmShapeInput S49.whole) shapeLaw :=
      measurePreserving_fst
    rw [hf.lintegral_comp hr.ennreal_ofReal]
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ => (Real.exp_pos _).le)).symm
    refine Integrable.of_bound hr.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hb ω
  rw [← hlim]
  have key : Tendsto (fun p => ∫⁻ x, test b p T x ∂palmShapeInput S49.whole) (𝓝[>] 0)
      (𝓝 (∫⁻ x, ENNReal.ofReal (Real.exp (-radialDeficit 0 x.1 T)) ∂palmShapeInput S49.whole)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence' (fun _ => 1)
      (Eventually.of_forall fun p => aemeasurable_test h b p T)
      (Eventually.of_forall fun p => ae_of_all _ fun x => ?_) (by simp) ?_
    · exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
        (neg_nonpos.2 (ext_nonneg b (radial_nonneg x.1) _ _)))
    · filter_upwards [good_ae h] with x hx
      exact (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).continuousAt.tendsto.comp
        (ext_tendsto b hx.1 T hx.2)
  exact key.congr' (eventually_mem_nhdsWithin.mono fun p hp => (radialMoment_eq h b hp T).symm)

end CriticalFK.P772
