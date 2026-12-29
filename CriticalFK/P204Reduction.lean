import CriticalFK.P204InterfaceWindows
import CriticalFK.P204Literature

/-! Assembly from the revised route. The geometric, slit-field and
locality obligations below are intermediate inputs, not additional inputs
permitted in the final target theorems. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P204

/-- All bookkeeping clauses use U6.1b and the global enumerator only. -/
theorem initial_bookkeeping (h : S10.U6_1b) (he : ComponentEnumeration)
    (p : Bool) (B : Window) (hB : S10.CoordinateBall B) :
    S10.ArcEnumerator B (S10.arcEnumeration B) ∧
    S10.IsArcIntensity p B (S10.arcIntensity p B) ∧
    IsSFiniteKernel (S10.arcIntensity p B) ∧
    S10.IsMarkedArcIntensity p B (S10.markedArcIntensity p B) ∧
    IsSFiniteKernel (S10.markedArcIntensity p B) ∧
    SigmaFinite (S10.arcCampbell p B) ∧
    (∀ᵐ x ∂S10.wallCampbell (S10.preliminaryLaw p),
      S10.ArcEnumeration B x.2 (S10.arcEnumeration B x.2)) := by
  have henum : S10.ArcEnumerator B (S10.arcEnumeration B) := Classical.epsilon_spec (he B hB)
  obtain ⟨hi, hsi, hm, hsm⟩ := arc_intensities_of h p B henum.1
  exact ⟨henum, hi, hsi, hm, hsm, arcCampbell_sigmaFinite_of h p B henum,
    wallCampbell_enumeration_of h p B henum⟩

theorem initial_assembly (h : S10.U6_1b) (he : ComponentEnumeration)
    (ha : InitialArmResampling) (hf : InitialSlitField) (hl : CollarLocalization)
    (hm : ArcMarginalSigmaFinite) : S10.L6_2_initial := by
  intro p B hB
  obtain ⟨henum, hi, hsi, hmi, hsmi, hs, hae⟩ := initial_bookkeeping h he p B hB
  exact ⟨henum, hi, hsi, hmi, hsmi, hs, hae,
    fun E hE _ A hA => initialArmResampling_window h ha p B hB henum E hE A hA,
    hf p B hB, (hl p B hB).1, (hl p B hB).2, hm p B hB⟩

theorem prefix_assembly (h : S10.U6_1b) (he : ComponentEnumeration)
    (ha : StoppedArmResampling) (hf : StoppedSlitField) : S10.L6_2_prefix := by
  intro p B hB S hS
  have henum : S10.ArcEnumerator B (S10.arcEnumeration B) := Classical.epsilon_spec (he B hB)
  exact ⟨fun E hE _ A hA => stoppedArmResampling_window h ha p B hB henum S hS E hE A hA,
    hf p B hB S hS⟩

end CriticalFK.P204
