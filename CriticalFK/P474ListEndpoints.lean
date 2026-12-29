import CriticalFK.P474ListTrunks
import CriticalFK.P474CollarPersistence

/-! Common quantum-time trunks and remaining domains, including the endpoint. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem list_trunks_closed (ht : S44.Q13_target) (htr : S44.Q13_transport)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let d := freshMarked w.2.1.1 (w.1 i)
      let e := freshMarked w.2.1.1 (w.1 j)
      let g := S44.geo c d.1.2 d.2 w.2.2
      let h := S44.geo c e.1.2 e.2 w.2.2
      let b := S44.branchInField d c w.2.2
      let b' := S44.branchInField e c w.2.2
      ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime →
        Unseparated b b'.parent.target H → ∀ t ≤ H,
          b.exploration.geometry.trunk t = b'.exploration.geometry.trunk t ∧
          S05.targetComponent d g (S05.completeAt 2 d g t) =
            S05.targetComponent e h (S05.completeAt 2 e h t) := by
  filter_upwards [clock_on_random_list ht htr hz c μ hu,
    list_regular htr hz c μ hu] with w hw hreg
  intro i j
  dsimp only
  intro H hH hU t htH
  have hcollar := collar_of_unseparated (hreg i).1 (hreg i).2 hU
  obtain ⟨s, φ, hs, hp⟩ := clockPrefix_beyond
    (fun s hs => by
      obtain ⟨_, _, φ, _, hp⟩ := hw i j s hs
      exact ⟨φ, hp⟩) hH hcollar
  have hts : (t : ℝ) < S05.quantumClock 2 _ _ s :=
    (NNReal.coe_le_coe.2 htH).trans_lt hs
  exact ⟨hp.trunk 2 hts, hp.target_complete 2 hts⟩

end CriticalFK.P474
