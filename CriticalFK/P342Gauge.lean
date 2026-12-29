import CriticalFK.P342Defs

/-! P342: the event that the finite end is outside a disk has positive probability. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P342
open S15

theorem measurable_planar : Measurable fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I := by fun_prop

instance : IsProbabilityMeasure planarGauge :=
  (Measure.isProbabilityMeasure_map_iff measurable_planar.aemeasurable).2 inferInstance

instance : IsProbabilityMeasure gaugeLaw := by unfold gaugeLaw; infer_instance

theorem measurableSet_far (R : ℝ) : MeasurableSet {w : ℂ | R < ‖w‖} := measurableSet_lt measurable_const measurable_norm

theorem planar_far (R : ℝ) : planarGauge {w : ℂ | R < ‖w‖} ≠ 0 := by
  have h1 : gaussianReal 0 1 (Ioi R) ≠ 0 := fun h => by
    have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioi] at this
    exact ENNReal.top_ne_zero this
  rw [planarGauge, Measure.map_apply measurable_planar (measurableSet_far R)]
  intro h
  have h2 : Ioi R ×ˢ (univ : Set ℝ) ⊆ (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * Complex.I) ⁻¹' {w : ℂ | R < ‖w‖} := by
    rintro ⟨x, y⟩ ⟨hx, -⟩
    have h3 := Complex.re_le_norm ((x : ℂ) + y * Complex.I)
    have e : ((x : ℂ) + y * Complex.I).re = x := by simp
    rw [e] at h3
    exact lt_of_lt_of_le hx h3
  have h3 := measure_mono_null h2 h
  rw [Measure.prod_prod, measure_univ, mul_one] at h3
  exact h1 h3

/-- The weight is an indicator. -/
theorem exterior_eq (R : ℝ) : exteriorGauge R =
    (gaugeLaw {ω | R < ‖gaugeEnd ω‖})⁻¹ • gaugeLaw.restrict {ω | R < ‖gaugeEnd ω‖} := by
  have hm : MeasurableSet {ω : GaugeSample | R < ‖gaugeEnd ω‖} := measurable_fst.snd (measurableSet_far R)
  have e : (fun ω : GaugeSample => if R < ‖gaugeEnd ω‖ then (1 : ℝ≥0∞) else 0) =
      {ω : GaugeSample | R < ‖gaugeEnd ω‖}.indicator 1 := by
    funext ω; simp [indicator_apply]
  rw [exteriorGauge, weightedPrototype, e, lintegral_indicator_one hm, withDensity_indicator_one hm]

theorem gauge_far (R : ℝ) : gaugeLaw {ω | R < ‖gaugeEnd ω‖} ≠ 0 := by
  have e : {ω : GaugeSample | R < ‖gaugeEnd ω‖} = ((univ : Set ((S01.ShapeSample × ℝ) × ℝ)) ×ˢ {w : ℂ | R < ‖w‖}) ×ˢ univ := by
    ext ω; simp [gaugeEnd]
  rw [e, gaugeLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, one_mul, mul_one]
  exact planar_far R

theorem exterior_prob (R : ℝ) : IsProbabilityMeasure (exteriorGauge R) := ⟨by
  rw [exterior_eq, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (gauge_far R) (measure_ne_top _ _)⟩

end CriticalFK.P342
