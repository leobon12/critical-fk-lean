import CriticalFK.P602Plan

/-! The area marginal of the two-ended sphere's height law. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P707

theorem measurable_totalReal :
    Measurable (fun ω => (S01.criticalTotal ω).toReal) :=
  (P47.measurable_criticalTotal P47.measurable_lateralCritical).ennreal_toReal

theorem measurable_areaReadout :
    Measurable (fun p : ℝ × S01.ShapeSample =>
      Real.exp (2 * p.1) * (S01.criticalTotal p.2).toReal) :=
  (measurable_fst.const_mul 2).exp.mul
    (measurable_totalReal.comp measurable_snd)

/-- At zero drift the height intensity is Lebesgue measure. -/
theorem heightIntensity_zero : S01.heightIntensity 0 = volume := by
  simp [S01.heightIntensity]

/-- The shape weight disappears at zero drift, and projection leaves the
area intensity. Positivity is used only almost surely. -/
theorem shape_height_area :
    (S01.shapeLaw.prod volume).map
      (fun p => Real.exp (2 * p.2) * (S01.criticalTotal p.1).toReal) =
        S01.areaIntensity 2 0 := by
  have hpos : ∀ᵐ ω ∂S01.shapeLaw, 0 < (S01.criticalTotal ω).toReal :=
    P602.total_positiveFinite.mono fun _ h => ENNReal.toReal_pos h.1.ne' h.2.ne
  have h := F12.height_area_product S01.shapeLaw (γ := 2) (a := 0)
    measurable_totalReal hpos (by norm_num)
  simp only [mul_zero, zero_div, Real.rpow_zero, ENNReal.ofReal_one,
    withDensity_const, one_smul, heightIntensity_zero] at h
  have hm : Measurable (fun p : S01.ShapeSample × ℝ =>
      (p.1, Real.exp (2 * p.2) * (S01.criticalTotal p.1).toReal)) :=
    measurable_fst.prodMk ((measurable_snd.const_mul 2).exp.mul
      (measurable_totalReal.comp measurable_fst))
  have : SFinite (S01.areaIntensity 2 0) := by
    unfold S01.areaIntensity
    infer_instance
  have hp := congrArg (fun μ : Measure (S01.ShapeSample × ℝ) => μ.map Prod.snd) h
  simpa only [Measure.map_map measurable_snd hm, Function.comp_def,
    Measure.map_snd_prod, measure_univ, one_smul] using hp

/-- The factor two in the height measure cancels the area Jacobian. -/
theorem twice_areaIntensity :
    (2 : ℝ≥0∞) • S01.areaIntensity 2 0 =
      (volume.restrict (Ioi 0)).withDensity (fun v => ENNReal.ofReal v⁻¹) := by
  unfold S01.areaIntensity
  rw [← withDensity_smul' 2 _ (by norm_num)]
  congr 1
  funext v
  simp only [Pi.smul_apply, smul_eq_mul, sub_zero, Real.rpow_neg_one]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

/-- Assembly: swap the independent coordinates, project to area, and restore
the factor two in the height law. -/
theorem Gap1_of : CriticalFK.P602.Gap1 := by
  change S49.heightLaw.map
    (fun p => Real.exp (2 * p.1) * (S01.criticalTotal p.2).toReal) = _
  rw [S49.heightLaw, Measure.prod_smul_left,
    Measure.map_smul _ measurable_areaReadout.aemeasurable]
  have hswap : (volume.prod S01.shapeLaw).map
      (fun p => Real.exp (2 * p.1) * (S01.criticalTotal p.2).toReal) =
        S01.areaIntensity 2 0 := by
    rw [← Measure.prod_swap (μ := S01.shapeLaw) (ν := (volume : Measure ℝ)),
      Measure.map_map measurable_areaReadout measurable_swap]
    exact shape_height_area
  rw [hswap, twice_areaIntensity]

end CriticalFK.P707
