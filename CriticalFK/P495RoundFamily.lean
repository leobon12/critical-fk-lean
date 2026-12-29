import CriticalFK.P495RoundTests

/-! P495: countably many placements detect every sufficiently close geometric witness. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

theorem round_candidate_family (x : FiniteMarked) :
    ∃ D : Set (RoundPlacement x false × RoundPlacement x true), D.Countable ∧
      ∀ (r : CutRecord) (L : ST2.State × Loop → ℝ), RecordGood r →
        (∀ j : Occurrence r.1.2.1, L (r.1.1, occurrenceLoop j) = intrinsicLength r.1.1 (occurrenceLoop j)) →
        ∀ ε > 0, (∃ G₀ G₁ η₀ η₁, Seamed (ε / 8) x r G₀ G₁ η₀ η₁) →
          ∃ p ∈ D, roundFullTest p L ε r := by
  obtain ⟨D₀, hc₀, hd₀⟩ := round_placements_countable x false
  obtain ⟨D₁, hc₁, hd₁⟩ := round_placements_countable x true
  refine ⟨D₀ ×ˢ D₁, hc₀.prod hc₁, ?_⟩
  intro r L hr hL ε hε hex
  obtain ⟨G₀, G₁, η₀, η₁, hg⟩ := hex
  obtain ⟨H₀, hp₀, he₀, hr₀, ho₀, hS₀, -⟩ := record_chart_closed hr false
  obtain ⟨H₁, hp₁, he₁, hr₁, ho₁, hS₁, -⟩ := record_chart_closed hr true
  obtain ⟨p₀, hpg₀, hpt₀⟩ := normalize_placement hr false hg.placed₀ hg.rim₀ hg.blue₀ H₀ hp₀ hr₀ ho₀ hS₀
  obtain ⟨p₁, hpg₁, hpt₁⟩ := normalize_placement hr true hg.placed₁ hg.rim₁ hg.blue₁ H₁ hp₁ hr₁ ho₁ hS₁
  obtain ⟨q₀, hq₀, hqg₀, hqt₀⟩ := round_post_approximation hd₀ p₀ H₀ (by positivity : 0 < ε / 8)
  obtain ⟨q₁, hq₁, hqg₁, hqt₁⟩ := round_post_approximation hd₁ p₁ H₁ (by positivity : 0 < ε / 8)
  refine ⟨(q₀, q₁), ⟨hq₀, hq₁⟩, roundFullTest_of_approx hr hL p₀ q₀ p₁ q₁ H₀ H₁ he₀ he₁ hS₀ hS₁ hε ?_
    hqg₀ hqg₁ hqt₀ hqt₁⟩
  rwa [hpg₀, hpg₁, hpt₀, hpt₁]

#print axioms round_candidate_family
end CriticalFK.P495
