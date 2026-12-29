import CriticalFK.P47Kernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P47
open S01

theorem measurable_radial (a : ℝ) :
    Measurable (fun x : ShapeSample × ℝ => radialDeficit a x.1 x.2) := by
  have hp : Measurable (fun x : ShapeSample × ℝ => (x.1.1, x.2.toNNReal)) :=
    measurable_fst.fst.prodMk measurable_snd.real_toNNReal
  have hn : Measurable (fun x : ShapeSample × ℝ => (x.1.2.1, (-x.2).toNNReal)) :=
    measurable_fst.snd.fst.prodMk measurable_snd.neg.real_toNNReal
  have hpos := (MoT.measurable_condPos 1 a).comp hp
  have hneg := (MoT.measurable_condPos 1 a).comp hn
  exact hpos.ite (measurableSet_le measurable_const measurable_snd) hneg

theorem radial_nonneg (a : ℝ) (ω : ShapeSample) (t : ℝ) :
    0 ≤ radialDeficit a ω t := by
  unfold radialDeficit
  split_ifs <;> exact MoT.condPos_nonneg _ _ _ _

theorem measurable_radial_plane (a : ℝ) :
    Measurable (fun x : ShapeSample × ℂ => radialDeficit a x.1 (Real.log ‖x.2‖)) :=
  (measurable_radial a).comp (measurable_fst.prodMk measurable_snd.norm.log)

theorem radial_plane_locallyIntegrable (a : ℝ) (ω : ShapeSample) :
    LocallyIntegrableOn (fun z : ℂ => radialDeficit a ω (Real.log ‖z‖))
      (points deletedPlane) := by
  let f : ℂ → ℝ := fun z => MoT.condPos 1 a ω.1 (Real.log ‖z‖).toNNReal
  let g : ℂ → ℝ := fun z => MoT.condPos 1 a ω.2.1 (-Real.log ‖z‖).toNNReal
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) := by
    apply continuous_norm.continuousOn.log
    intro z hz
    have hz' : z ≠ 0 := by
      simpa [points, deletedPlane, win, isOpen_compl_singleton.interior_eq] using hz
    exact norm_ne_zero_iff.mpr hz'
  have hf : ContinuousOn f (points deletedPlane) :=
    (MoT.continuous_condPos 1 a ω.1).comp_continuousOn (continuous_real_toNNReal.comp_continuousOn hl)
  have hg : ContinuousOn g (points deletedPlane) :=
    (MoT.continuous_condPos 1 a ω.2.1).comp_continuousOn
      (continuous_real_toNNReal.comp_continuousOn hl.neg)
  apply ((hf.add hg).locallyIntegrableOn deletedPlane.isOpen.measurableSet).mono
    (((measurable_radial_plane a).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
  apply ae_of_all
  intro z
  have hf0 : 0 ≤ f z := MoT.condPos_nonneg _ _ _ _
  have hg0 : 0 ≤ g z := MoT.condPos_nonneg _ _ _ _
  change ‖radialDeficit a ω (Real.log ‖z‖)‖ ≤ ‖f z + g z‖
  rw [Real.norm_eq_abs, abs_of_nonneg (radial_nonneg _ _ _),
    Real.norm_eq_abs, abs_of_nonneg (add_nonneg hf0 hg0)]
  unfold radialDeficit
  split_ifs <;> dsimp [f, g] at * <;> linarith

theorem measurable_cylinderShape (a : ℝ) : Measurable (cylinderShape a) := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  have hf : Measurable (fun ω : ShapeSample => lateralField ω φ) :=
    (LQGMetric.measurable_distOn_apply φ).comp
      ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd.snd)
  have hg : Measurable (fun ω : ShapeSample =>
      ∫ z, radialDeficit a ω (Real.log ‖z‖) * φ z) :=
    (((measurable_radial_plane a).mul (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right).measurable
  convert hf.sub hg using 1
  ext ω
  change lateralField ω φ - regular deletedPlane _ φ = _
  rw [Lib.N25_2.regular_apply (radial_plane_locallyIntegrable a ω)]
  rfl

theorem measurable_criticalCylinderMeasure (hm : Measurable lateralCritical) :
    Measurable criticalCylinderMeasure := by
  let κ : Kernel ShapeSample ℂ := ⟨lateralCritical, hm⟩
  letI : IsSFiniteKernel κ := lateralKernel_sfinite hm
  have hf : Measurable (fun x : ShapeSample × ℂ =>
      ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 x.1 (Real.log ‖x.2‖)))) :=
    ((measurable_radial_plane 0).const_mul (-2)).exp.ennreal_ofReal
  have he : (fun ω => (κ.withDensity (fun ω z =>
      ENNReal.ofReal (Real.exp (-2 * radialDeficit 0 ω (Real.log ‖z‖))))) ω) =
      criticalCylinderMeasure := by
    funext ω
    rw [Kernel.withDensity_apply _ hf]
    rfl
  exact he ▸ (κ.withDensity _).measurable

theorem measurable_criticalTotal (hm : Measurable lateralCritical) :
    Measurable criticalTotal :=
  (Measure.measurable_coe MeasurableSet.univ).comp (measurable_criticalCylinderMeasure hm)

theorem measurable_criticalCylinderField (hm : Measurable lateralCritical) :
    Measurable criticalCylinderField := by
  apply LQGMetric.measurable_distOn_iff.mpr
  intro φ
  simp only [criticalCylinderField, Lib.N25_2Pin.shift_apply]
  exact ((LQGMetric.measurable_distOn_apply φ).comp (measurable_cylinderShape 0)).add
    ((((measurable_criticalTotal hm).ennreal_toReal.log.neg).div_const 2).mul_const _)

theorem measurable_normalizedCylinderArea (hm : Measurable lateralCritical) :
    Measurable normalizedCylinderArea := by
  apply Measure.measurable_measure.mpr
  intro s hs
  simp only [normalizedCylinderArea, Measure.smul_apply, smul_eq_mul]
  exact (measurable_criticalTotal hm).inv.mul
    ((Measure.measurable_coe hs).comp (measurable_criticalCylinderMeasure hm))

end CriticalFK.P47
