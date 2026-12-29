import CriticalFK.P801Defs

/-! Two conditional Gaussian characters of one variable, for a small and a
large record: if the variances are close then the means are close on the
success event. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1150

variable {Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

theorem weight (h𝒢 : 𝒢 ≤ mΩ) {G : Set Ω} (hG : MeasurableSet[𝒢] G) {F H w : Ω → ℂ}
    (hF : Integrable F P) (hH : StronglyMeasurable[𝒢] H) (hHi : Integrable H P)
    (hw : StronglyMeasurable[𝒢] w) (hw1 : ∀ ω, ‖w ω‖ ≤ 1)
    (h : ∀ E, MeasurableSet[𝒢] E → E ⊆ G → ∫ ω in E, F ω ∂P = ∫ ω in E, H ω ∂P) :
    ∫ ω in G, F ω * w ω ∂P = ∫ ω in G, H ω * w ω ∂P := by
  have hG' := h𝒢 _ hG
  have hc : H =ᵐ[P.restrict G] (P.restrict G)[F | 𝒢] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq h𝒢 hF.restrict
      (fun _ _ _ => hHi.restrict.integrableOn) (fun E hE _ => ?_) hH.aestronglyMeasurable
    rw [Measure.restrict_restrict (h𝒢 _ hE)]
    exact (h _ (hE.inter hG) inter_subset_right).symm
  have hwm := (hw.mono h𝒢).aestronglyMeasurable (μ := P.restrict G)
  have hi : Integrable (fun ω => F ω * w ω) (P.restrict G) :=
    hF.restrict.mul_bdd (c := 1) hwm (ae_of_all _ hw1)
  have hm := condExp_bilin_of_stronglyMeasurable_right (m := 𝒢) (μ := P.restrict G)
    (.mul ℝ ℂ) (f := F) (g := w) hw hi hF.restrict
  rw [← integral_condExp h𝒢 (f := fun ω => F ω * w ω)]
  refine integral_congr_ae ?_
  filter_upwards [hm, hc] with ω h1 h2
  refine h1.trans ?_
  rw [h2]
  rfl

end CriticalFK.P1150
