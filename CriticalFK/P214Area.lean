import CriticalFK.P214Probability
import CriticalFK.P214Literature
import CriticalFK.S10StatementsEnergy

/-! Complete measure-theoretic reduction of U6.2f to its local-set input.
`PairedSurvival` itself is proved in `P214Main.lean`. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.P214
open S10

theorem U6_2f_iff_pairedSurvival : U6_2f ↔ PairedSurvival := by
  constructor
  · intro h U hU c
    exact ⟨(h U hU c).1, (h U hU c).2.2.2.1⟩
  · intro h U hU c
    obtain ⟨hm, hp⟩ := h U hU c
    have := probability_of_pair_survival (jordanWindow_nonempty hU) hp
    have he : ∀ k : ℕ,
        (∫⁻ h, volume (activeAreaSet U c h (2 * k)) ∂gffLaw U (fun _ => c * heightGap)) =
          (1 / 2 : ℝ≥0∞) ^ k * volume (points U) :=
      fun k => expected_active_area (hm (2 * k)) (fun z hz => hp z hz k)
    exact ⟨hm, he, expected_active_area_bound he, hp, ae_countable_points_terminate hp⟩

/-- Absolute continuity transports the countable sample conclusion of
U6.2f; it is not used to transport its exact expectations. -/
theorem countable_termination_under_ac (h : U6_2f) (U : Window)
    (hU : IsJordanWindow U) (c : ℝ) (μ : Measure (Fld U))
    (hμ : μ ≪ gffLaw U (fun _ => c * heightGap))
    (z : ℕ → ℂ) (hz : ∀ i, z i ∈ points U) :
    ∀ᵐ h ∂μ, ∀ i, ∃ N : ℕ, ∀ n ≥ N, z i ∉ activeAreaSet U c h n :=
  hμ.ae_le ((h U hU c).2.2.2.2 z hz)

end CriticalFK.P214

#print axioms CriticalFK.P214.U6_2f_iff_pairedSurvival
#print axioms CriticalFK.P214.countable_termination_under_ac
