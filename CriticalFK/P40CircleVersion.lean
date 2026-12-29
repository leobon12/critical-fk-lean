import CriticalFK.P40LocalBridge

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open IGBlueprint.Lib
namespace CriticalFK.P40

/-- A pinned restriction has a representative with both simultaneous circle limits. -/
def PinnedCircleGood (V : Window) (ρ : Test V) (g : Fld V) : Prop :=
  ∃ H : PlaneField, PlaneCircleGood H ∧ S01.pin ρ (restrictField V H) = g

lemma ae_pinnedCircleGood (V : Window) (ρ : Test V) :
    ∀ᵐ g ∂S01.pinnedReference V ρ, PinnedCircleGood V ρ g := by
  letI := ReferenceObjects_of.1
  apply N79_1Image.ae_map_of_standard (measurable_pin_restrict le_top ρ).aemeasurable
  exact ae_planeCircleGood.mono fun h hh => ⟨h, hh, rfl⟩

lemma localAC_pinnedCircleGood {P : Measure PlaneField} {U V : Window} {ρ : Test V}
    (hac : S01.PinnedAC (P.map (restrictField U)) V ρ) :
    ∀ᵐ h ∂P, PinnedCircleGood V ρ (S01.pin ρ (restrictField V h)) := by
  have h1 := hac.2.2.ae_le (ae_pinnedCircleGood V ρ)
  have h2 := ae_of_ae_map (measurable_pin_restrict hac.1 ρ).aemeasurable h1
  have h3 := ae_of_ae_map (N2_3R.measurable_restrictField (U := ⊤) (V := U) le_top).aemeasurable h2
  simpa only [restrict_restrict hac.1] using h3

/-- The literal local circle average and ST2's literal circle average agree on one conull event. -/
theorem CircleVersionBridge_of : S01.CircleVersionBridge := by
  intro P hP U hAC
  obtain ⟨V, ρ, hcover, hac⟩ := hAC
  have hv (n : ℕ) : V n ≤ U := by
    intro z hz
    change z ∈ points U
    rw [hcover]
    exact mem_iUnion.mpr ⟨n, hz⟩
  have hn (n : ℕ) : ∀ᵐ h ∂P, (points (V n)).Nonempty →
      PinnedCircleGood (V n) (ρ n) (S01.pin (ρ n) (restrictField (V n) h)) := by
    by_cases hne : (points (V n)).Nonempty
    · exact (localAC_pinnedCircleGood (hac n hne).1).mono fun _ hh _ => hh
    · exact ae_of_all _ fun _ hh => False.elim (hne hh)
  filter_upwards [ae_all_iff.mpr hn] with h hh
  intro K hK hKU
  obtain ⟨δ, hδ, hballs⟩ := lebesgue_number_lemma_of_metric hK
    (fun n => (V n).isOpen) (hKU.trans hcover.subset)
  refine ⟨δ, hδ, fun z hz r hr => ?_⟩
  obtain ⟨n, hball⟩ := hballs z hz
  obtain ⟨H, hH, he⟩ := hh n ⟨z, hball (mem_ball_self hδ)⟩
  exact circle_eq_of_pin (hv n) (ρ n) he.symm hH hr.1
    ((closedBall_subset_ball hr.2).trans hball)

end CriticalFK.P40
