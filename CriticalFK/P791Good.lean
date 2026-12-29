import CriticalFK.P602Area
import CriticalFK.P626Good
import CriticalFK.P612CutUnique
import CriticalFK.P321Main

/-! P791: almost every two-ended sphere has a good critical area, also seen along the cuts. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P791
open S49 ST3

theorem shape_good : ∀ᵐ ω ∂S01.shapeLaw,
    P47.CriticalGood (S01.chargedCylinder 2 (S01.cylinderShape 0 ω)) := by
  filter_upwards [P47.lateral_criticalGood P94.E2_1_proved,
    P49.radialDeficit_good] with ω hg hr
  have hu : ContinuousOn (fun z : ℂ => -S01.radialDeficit 0 ω (Real.log ‖z‖))
      (points deletedPlane) :=
    ((hr 0).1.comp_continuousOn P47.continuousOn_lognorm).neg
  have he : S01.chargedCylinder 2 (S01.cylinderShape 0 ω) =
      S01.chargedCylinder 2 (S01.lateralField ω) +
        regular deletedPlane (fun z => -S01.radialDeficit 0 ω (Real.log ‖z‖)) := by
    rw [MoT.S03S2.reg_neg (P47.radial_plane_locallyIntegrable 0 ω)]
    unfold S01.chargedCylinder S01.cylinderShape
    abel
  rw [he]
  exact P47.criticalGood_add hg hu

theorem twoEnded_good : ∀ᵐ h ∂twoEnded, P47.CriticalGood h := by
  have hb : StandardBorelSpace S01.ShapeSample := P321.shape_standard
  have hc : StandardBorelSpace CField := LQGMetric.standardBorelSpace_distOn deletedPlane
  have hs := (Measure.quasiMeasurePreserving_snd
    (μ := (2 : ℝ≥0∞) • (volume : Measure ℝ)) (ν := S01.shapeLaw)).ae shape_good
  have hS : SFinite heightLaw := inferInstance
  unfold twoEnded
  apply S34J1.ae_map' P602.measurable_twoEndedAt
  filter_upwards [hs] with p hp
  rw [twoEndedAt, F12.charged_shift]
  exact P47.criticalGood_add hp (u := fun _ => p.1) continuousOn_const

/-- An almost sure property of the field holds along the cuts; no measurability is needed. -/
theorem cut_field_ae {J : Measure (Rec deletedPlane)} (hJ : SphereCut J)
    {P : CField → Prop} (hP : ∀ᵐ h ∂twoEnded, P h) : ∀ᵐ r ∂J, P r.1.1.1 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  have hprod : ∀ᵐ x ∂twoEnded.prod whole, x.1 ∉ N :=
    Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 h0)
  have mA : MeasurableSet {y : (CField × LoopCollection) × Loop | y.1.1 ∈ N} :=
    measurable_fst.fst mN
  have hc : Measurable fun x : CField × LoopCollection =>
      (counting S49.around x.2).map (Prod.mk x) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    let κ : ProbabilityTheory.Kernel (CField × LoopCollection) Loop :=
      (P612.countKernel hJ.count).comap Prod.snd measurable_snd
    have h1 := ProbabilityTheory.Kernel.measurable_kernel_prodMk_left (κ := κ) hA
    convert h1 using 1
    funext x
    exact Measure.map_apply measurable_prodMk_left hA
  have hb : J.map Prod.fst {y : (CField × LoopCollection) × Loop | y.1.1 ∈ N} = 0 := by
    rw [hJ.base, Measure.bind_apply mA hc.aemeasurable]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [hprod] with x hx
    rw [Measure.map_apply measurable_prodMk_left mA]
    have he : Prod.mk x ⁻¹' {y : (CField × LoopCollection) × Loop | y.1.1 ∈ N} =
        (∅ : Set Loop) := by
      ext z
      simp [hx]
    rw [he, measure_empty]
  rw [Measure.map_apply measurable_fst mA] at hb
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hb] with r hr
  by_contra hc
  exact hr (hN hc)

end CriticalFK.P791

#print axioms CriticalFK.P791.cut_field_ae
