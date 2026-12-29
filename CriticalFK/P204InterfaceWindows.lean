import CriticalFK.P204Interface
import CriticalFK.P204StoppedReadout

/-! Recover the skeleton's finite-window statements from the stronger
part-F integral identities. No finiteness assumption is used in this bridge. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P204

/-- Rectangular events are tests of the full joint integral identity.
Almost-everywhere measurable readouts suffice, even for infinite measures. -/
theorem resampling_window {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) {R : X → Y} {T : X → Z}
    (hR : AEMeasurable R μ) (hT : AEMeasurable T μ)
    (K : X → Measure Z)
    (h : ∀ F : Y × Z → ℝ≥0∞, Measurable F →
      (∫⁻ x, F (R x, T x) ∂μ) = ∫⁻ x, ∫⁻ z, F (R x, z) ∂K x ∂μ)
    {E : Set Y} (hE : MeasurableSet E) {A : Set Z} (hA : MeasurableSet A) :
    μ {x | R x ∈ E ∧ T x ∈ A} = ∫⁻ x in R ⁻¹' E, K x A ∂μ := by
  have htest := h ((E ×ˢ A).indicator (fun _ => 1))
    (measurable_const.indicator (hE.prod hA))
  have hleft : (∫⁻ x, (E ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (R x, T x) ∂μ) =
      μ {x | R x ∈ E ∧ T x ∈ A} := by
    change (∫⁻ x, {x | R x ∈ E ∧ T x ∈ A}.indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ) = _
    have hn : NullMeasurableSet {x | R x ∈ E ∧ T x ∈ A} μ :=
      (hR.prodMk hT).nullMeasurable (hE.prod hA)
    rw [lintegral_indicator₀ hn]
    simp
  have hright : (∫⁻ x, ∫⁻ z, (E ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (R x, z)
      ∂K x ∂μ) = ∫⁻ x in R ⁻¹' E, K x A ∂μ := by
    rw [← lintegral_indicator₀ (hR.nullMeasurable hE)]
    apply lintegral_congr
    intro x
    by_cases hx : R x ∈ E
    · simp only [indicator_of_mem (show x ∈ R ⁻¹' E from hx)]
      have he : (fun z => (E ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (R x, z)) =
          A.indicator (fun _ => 1) := by
        funext z
        by_cases hz : z ∈ A <;> simp [Set.indicator, hx, hz]
      rw [he, lintegral_indicator hA]
      simp
    · have he : (fun z => (E ×ˢ A).indicator (fun _ => (1 : ℝ≥0∞)) (R x, z)) =
          fun _ => 0 := by funext z; simp [Set.indicator, hx]
      rw [he, lintegral_zero, indicator_of_notMem (show x ∉ R ⁻¹' E from hx)]
  exact hleft.symm.trans (htest.trans hright)

theorem initialArmResampling_window (h : S10.U6_1b) (hA : InitialArmResampling)
    (p : Bool) (B : Window) (hB : S10.CoordinateBall B)
    (he : S10.ArcEnumerator B (S10.arcEnumeration B))
    (E : Set S10.ArcData) (hE : MeasurableSet E)
    (A : Set Curve) (hA' : MeasurableSet A) :
    S10.arcCampbell p B {x | x.2 ∈ E ∧ S10.complementaryArm x.1.2 x.2.arc ∈ A} =
      ∫⁻ x in Prod.snd ⁻¹' E, S10.complementaryArmLaw x.2.arc A ∂S10.arcCampbell p B :=
  resampling_window _ measurable_snd.aemeasurable (arcRemainder_aemeasurable_of h p B he)
    (fun x => S10.complementaryArmLaw x.2.arc) (hA p B hB) hE hA'

theorem stoppedArmResampling_window (h : S10.U6_1b) (hA : StoppedArmResampling)
    (p : Bool) (B : Window) (hB : S10.CoordinateBall B)
    (he : S10.ArcEnumerator B (S10.arcEnumeration B))
    (S : PrefixStop) (hS : S.Valid)
    (E : Set (S10.ArcData × S10.ArcData)) (hE : MeasurableSet E)
    (A : Set Curve) (hA' : MeasurableSet A) :
    let M := (S10.arcCampbell p B).restrict {x | S10.arcRemainder x ∈ S.live}
    let R := fun x => S10.arcPrefixRecord x S
    M {x | R x ∈ E ∧ (S10.arcRemainder x).after (S.cut (S10.arcRemainder x)) ∈ A} =
      ∫⁻ x in R ⁻¹' E, S10.complementaryArmLaw (S10.extendedArcData x S).arc A ∂M := by
  have hr := arcRemainder_aemeasurable_of h p B he
  exact resampling_window _ (arcPrefixRecord_aemeasurable hr hS).restrict
    (stoppedTail_aemeasurable hr hS)
    (fun x => S10.complementaryArmLaw (S10.extendedArcData x S).arc)
    (hA p B hB S hS) hE hA'

end CriticalFK.P204
