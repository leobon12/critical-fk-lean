import CriticalFK.P54AreaLocal
import CriticalFK.P54EndArea

/-! The Borel sphere area reader and its identification under the critical law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 MoT.S03S2

def sphereArea (H : ST2.HMinusOne) : Measure ST2.Sphere :=
  (gluedArea (ST2.localField 2 H)).map pt

theorem measurable_sphereArea : Measurable sphereArea :=
  (Measure.measurable_map pt P49.measurable_pt).comp
    (measurable_gluedArea.comp (P11.measurable_localField 2))

theorem sampled_goodChaos (h22 : S01.L2_2)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      GoodChaos sampledPlaneWindow
        (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))) :=
  ae_of_ae_map (measurable_stateField _).aemeasurable
    (h22 _ _ sampledPlaneLaw_probability hloc).1.2.1

theorem sampledChaos_nonzero {s : ST2.State}
    (he : puncturedArea s.1 = (s.2 : Measure ST2.Sphere)) :
    criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1)) ≠ 0 := by
  intro hn
  have he' := congrArg (fun μ : Measure ST2.Sphere => μ univ) he
  simp [puncturedArea, hn] at he'

theorem sphereArea_eq_punctured {s : ST2.State}
    (hg : GoodChaos sampledPlaneWindow
      (criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 s.1))))
    (he : puncturedArea s.1 = (s.2 : Measure ST2.Sphere)) :
    sphereArea s.1 = puncturedArea s.1 := by
  have hU : (points sampledPlaneWindow)ᶜ.Finite := by
    rw [sampledWindow_points, compl_compl]
    exact Set.toFinite _
  exact congrArg (fun μ : Measure ℂ => μ.map pt)
    (gluedArea_cofinite hU hg (sampledChaos_nonzero he))

theorem sphereArea_equals_nu (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), sphereArea s.1 = (s.2 : Measure ST2.Sphere) := by
  filter_upwards [sampled_goodChaos h22 hloc, puncturedArea_equals_nu h26 hends h22 hc]
    with s hg he
  exact (sphereArea_eq_punctured hg he).trans he

theorem sampled_goodChaos_chg (h22 : S01.L2_2)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (U V : Window) (hU : U ≤ sampledPlaneWindow)
    (f : ℂ → ℂ) (hf : MoT.ConfOnto f V U) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      GoodChaos V (criticalChaos (MoT.chg 2 V f (restrictField U (ST2.localField 2 s.1)))) := by
  let P := sampledPlaneLaw.map (restrictField U)
  haveI := sampledPlaneLaw_probability
  haveI : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      (Lib.N2_3R.measurable_restrictField hU).aemeasurable).mpr inferInstance
  have H := h22 U P inferInstance (localAC_restrict hloc U hU)
  have ht := H.2.2.2 V f hf
  haveI : IsProbabilityMeasure (P.map (MoT.chg 2 V f)) :=
    (Measure.isProbabilityMeasure_map_iff ht.1.aemeasurable).mpr inferInstance
  have hg := ae_of_ae_map ht.1.aemeasurable (h22 V _ inferInstance ht.2).1.2.1
  change ∀ᵐ h ∂sampledPlaneLaw.map (restrictField U), _ at hg
  rw [restricted_sampledPlaneLaw U hU] at hg
  exact ae_of_ae_map (measurable_stateField U).aemeasurable hg

end CriticalFK.P54
