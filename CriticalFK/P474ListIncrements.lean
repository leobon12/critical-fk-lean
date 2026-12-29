import CriticalFK.P474PlanDefs
import CriticalFK.P474ListSurvival
import CriticalFK.P474MatchedIncrements
import CriticalFK.P474ChildImages

/-! The increment clause and boundary-image clause reduce to the same side
agreement. Neither reduction uses raw splits at exceptional times. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

def ListSideAgreement (c : ℝ) (w : (ℕ → ℝ) × FieldInput) : Prop :=
  ∀ i j (H : ℝ≥0), (H : ℝ≥0∞) < (listBranch c w i).exploration.lifetime →
    Unseparated (listBranch c w i) (listBranch c w j).parent.target H →
    ∀ n ch dh, (listBranch c w i).exploration.offspring n = some ch →
      (listBranch c w j).exploration.offspring n = some dh → ch.time ≤ H →
      ch.side = dh.side

theorem list_increments_of_sides (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1)
    (hs : ∀ᵐ w ∂μ.prod (signedInputLaw z c), ListSideAgreement c w) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j (H : ℝ≥0),
      (H : ℝ≥0∞) < (listBranch c w i).exploration.lifetime →
      Unseparated (listBranch c w i) (listBranch c w j).parent.target H →
      ∀ t ≤ H, (listBranch c w i).exploration.lengths.val t -
        (listBranch c w i).exploration.lengths.val 0 =
        (listBranch c w j).exploration.lengths.val t -
        (listBranch c w j).exploration.lengths.val 0 := by
  filter_upwards [list_children_closed ht htr h hm hz c μ hu,
    good_on_random_list htr hm hz c μ hu,
    list_path_recovery htr h hz c μ hu,
    list_survival ht htr hz c μ hu, hs] with w hc hg hr hv hs
  have hp (i j : ℕ) (H : ℝ≥0)
      (hH : (H : ℝ≥0∞) < (listBranch c w i).exploration.lifetime)
      (hU : Unseparated (listBranch c w i) (listBranch c w j).parent.target H) :
      SameOffspringBefore (listBranch c w i) (listBranch c w j) H := by
    intro n ch hn htH
    obtain ⟨dh, hd, hdt, _, _, _, hl, hpos⟩ := hc i j H hH hU n ch hn htH
    exact ⟨dh, hd, hdt, (hs i j H hH hU n ch dh hn hd htH).symm, hl, hpos⟩
  intro i j H hH hU t htH
  obtain ⟨hH', hU'⟩ := hv i j H hH hU
  exact increments_of_offspring (hg i).2.2.2.2.1 (hg j).2.2.2.2.1
    (hr i) (hr j) hH hH' (hp i j H hH hU) (hp j i H hH' hU') htH

end CriticalFK.P474
