import CriticalFK.P2262Twin

/-! P2262, part 3: a step of time d of the Cauchy path which is longer than ε ends in a set U with probability at most d/(2ε²) times the measure of U. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2262
open F04 P143 P1644

variable {μ : Measure SP}

theorem step_bound (hμ : IsC μ) {U : Set ℝ} (hU : MeasurableSet U) {ε : ℝ} (hε : 0 < ε) (s : ℝ≥0) {d : ℝ≥0} (hd : 0 < d) :
    μ {w | ε < |w.val (s + d) - w.val s| ∧ w.val (s + d) ∈ U} ≤ ENNReal.ofReal (d / (2 * ε ^ 2)) * volume U := by
  have := hμ.prob
  have hi : IndepFun (fun w : SP => w.val s) (fun w : SP => (shift s w).val d) μ := indep_past_shift hμ (past_eval hμ le_rfl) (G := fun w : SP => w.val d) (measurable_eval d)
  have m2 : Measurable fun w : SP => (shift s w).val d := (measurable_eval d).comp (measurable_shift s)
  have hE : MeasurableSet {p : ℝ × ℝ | ε < |p.2| ∧ p.1 + p.2 ∈ U} := (measurableSet_lt (f := fun _ => ε) (g := fun p : ℝ × ℝ => |p.2|) (by fun_prop) (by fun_prop)).inter (MeasurableSet.preimage hU (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2))
  have e : {w : SP | ε < |w.val (s + d) - w.val s| ∧ w.val (s + d) ∈ U} = (fun w : SP => (w.val s, (shift s w).val d)) ⁻¹' {p : ℝ × ℝ | ε < |p.2| ∧ p.1 + p.2 ∈ U} := by
    ext w
    have h : (shift s w).val d = w.val (s + d) - w.val s := rfl
    simp only [mem_ofPred_eq, mem_preimage, h, add_sub_cancel]
  have hl : μ.map (fun w : SP => (shift s w).val d) = cauchyMeasure 0 (cauchyTimeScale d) := by
    rw [← (hμ.law d).map_eq]
    exact (Measure.map_map (measurable_eval d) (measurable_shift s)).symm.trans (by rw [(shift_preserving hμ s).map_eq])
  have p1 : IsProbabilityMeasure (μ.map fun w : SP => w.val s) := (Measure.isProbabilityMeasure_map_iff (measurable_eval s).aemeasurable).2 inferInstance
  have p2 : IsProbabilityMeasure (μ.map fun w : SP => (shift s w).val d) := (Measure.isProbabilityMeasure_map_iff m2.aemeasurable).2 inferInstance
  rw [e, ← Measure.map_apply ((measurable_eval s).prodMk m2) hE, (indepFun_iff_map_prod_eq_prod_map_map (measurable_eval s).aemeasurable m2.aemeasurable).1 hi, Measure.prod_apply hE]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal (d / (2 * ε ^ 2)) * volume U) fun a => ?_).trans (by simp)
  rw [hl, cauchyMeasure_of_scale_ne_zero _ (SmallBall.scale_ne_zero hd)]
  have hS : MeasurableSet (Prod.mk a ⁻¹' {p : ℝ × ℝ | ε < |p.2| ∧ p.1 + p.2 ∈ U}) := measurable_prodMk_left hE
  rw [withDensity_apply _ hS]
  refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal (d / (2 * ε ^ 2))) fun z hz => ?_).trans ?_
  · refine ENNReal.ofReal_le_ofReal ?_
    have hz : ε < |z| := hz.1
    have h1 : ε ^ 2 ≤ (z - 0) ^ 2 + (cauchyTimeScale d : ℝ) ^ 2 := by
      rw [sub_zero, ← sq_abs z]
      have := pow_le_pow_left₀ hε.le hz.le 2
      have := sq_nonneg (cauchyTimeScale d : ℝ)
      linarith
    rw [cauchyPDFReal_def]
    have h2 : Real.pi⁻¹ * (cauchyTimeScale d : ℝ) = d / 2 := by
      change Real.pi⁻¹ * (Real.pi / 2 * d) = d / 2
      field_simp
    rw [h2]
    calc (d : ℝ) / 2 * ((z - 0) ^ 2 + (cauchyTimeScale d : ℝ) ^ 2)⁻¹ ≤ d / 2 * (ε ^ 2)⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) (by positivity)
      _ = d / (2 * ε ^ 2) := by field_simp
  · rw [setLIntegral_const]
    refine mul_le_mul_right ?_ _
    calc _ ≤ volume ((fun z => a + z) ⁻¹' U) := measure_mono fun z hz => hz.2
      _ = volume U := measure_preimage_add _ _ _

end CriticalFK.P2262
