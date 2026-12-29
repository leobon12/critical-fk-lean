import CriticalFK.P469Plan
import CriticalFK.P771Contact
import CriticalFK.P771Tree

/-! P469.Gap8. One good quantum field is fixed by Fubini; the cutting tree is projected away on the free field. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT IGBlueprint.Lib
open scoped Classical ENNReal NNReal
namespace CriticalFK.P771
open S44 P25 P468

/-- **Gap 8 of P469.** The clause `Q13_meet` is not needed. -/
theorem Gap8_of : CriticalFK.P469.Gap8 := by
  intro _ hB hF h12
  have : SFinite S41.D2 := by unfold S41.D2; infer_instance
  have : IsProbabilityMeasure zeroLaw := P469.zeroLaw_probability
  have : NeZero S41.D2 := ⟨D2_ne_zero⟩
  obtain ⟨V, -, hV⟩ := P469.nest_pair_clock hF h12
  have hC : ∀ᵐ x ∂duoLaw, S42.Canonical (nestLens .left x) := by
    obtain ⟨_, _, _, _, _, _, _, h⟩ := hF
    exact h.mono fun x hx => hx.2 .left
  have hx : ∀ᵐ x ∂S41.D2.prod zeroLaw,
      (∀ s σ v, bead s x σ = some v → GoodNode s σ.length v) ∧ trunkLen .left x < ⊤ ∧
      S42.Canonical (nestLens .left x) ∧ S42.Fills (nestLens .left x) ∧
      S42.Shrinks (nestLens .left x) := by
    change ∀ᵐ x ∂duoLaw, _
    filter_upwards [hB.1, hV, hC] with x h1 h2 h3
    have h4 := h2.2.2.1 .right
    exact ⟨h1, (ENNReal.toReal_pos_iff.1 h2.1).2, h3, h4.1, h4.2.1⟩
  obtain ⟨φ, hφ⟩ := (Measure.ae_ae_of_ae_prod hx).exists
  filter_upwards [hφ, ae_tree φ] with ψ h ht
  obtain ⟨ω, h1, h2, h3, h4⟩ := ht
  exact contactNest_of (x := (φ, ψ)) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 h1 h2 h3 h4

end CriticalFK.P771

#print axioms CriticalFK.P771.Gap8_of
