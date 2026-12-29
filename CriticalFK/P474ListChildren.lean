import CriticalFK.P474Lifetime
import CriticalFK.P474QuantumPrefixes
import CriticalFK.P474ListEndpoints

/-! Corresponding child disks before two random targets separate. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem list_dyadicKey (ht : S44.Q13_transport) (h : S44.P5_3)
    (hm : S44.P5_3_mixed) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i,
      DyadicKey (listCut c i w).1 (listCut c i w).2 := by
  filter_upwards [list_finite_positive_lifetime ht h hz c μ hu,
    good_on_random_list ht hm hz c μ hu, list_regular ht hz c μ hu]
    with w hζ hg hr
  intro i
  exact dyadicKey_of (hg i).2.2.2.2.1 (hg i).2.2.2.2.2
    (late_of_intrinsic (hr i).1 (hr i).2 (hg i).2.2.2.2.1
      (hg i).2.2.2.2.2 (hζ i).1 (hζ i).2 (hg i).2.2.1)

theorem list_children_closed (ht : S44.Q13_target) (htr : S44.Q13_transport)
    (h : S44.P5_3) (hm : S44.P5_3_mixed)
    {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) (c : ℝ)
    (μ : Measure (ℕ → ℝ)) [IsProbabilityMeasure μ]
    (hu : ∀ᵐ u ∂μ, ∀ n, u n ∈ Ioo (0 : ℝ) 1) :
    ∀ᵐ w ∂μ.prod (signedInputLaw z c), ∀ i j,
      let b := S44.branchInField (freshMarked w.2.1.1 (w.1 i)) c w.2.2
      let b' := S44.branchInField (freshMarked w.2.1.1 (w.1 j)) c w.2.2
      ∀ H : ℝ≥0, (H : ℝ≥0∞) < b.exploration.lifetime →
        Unseparated b b'.parent.target H → ∀ n ch,
        b.exploration.offspring n = some ch → ch.time ≤ H →
        ∃ ch', b'.exploration.offspring n = some ch' ∧
          ch'.time = ch.time ∧ ch'.chart = ch.chart ∧ ch'.disk = ch.disk ∧
          ch'.root = ch.root ∧ ch'.perimeter = ch.perimeter ∧ ch'.positive = ch.positive := by
  filter_upwards [clock_on_random_list ht htr hz c μ hu,
    list_regular htr hz c μ hu, good_on_random_list htr hm hz c μ hu,
    list_dyadicKey htr h hm hz c μ hu] with w hw hr hg hk
  intro i j
  dsimp only
  intro H hH hU n ch hn htH
  have hcollar := collar_of_unseparated (hr i).1 (hr i).2 hU
  obtain ⟨s, φ, hs, hp⟩ := clockPrefix_beyond
    (fun s hs => by
      obtain ⟨_, _, φ, _, hp⟩ := hw i j s hs
      exact ⟨φ, hp⟩) hH hcollar
  exact hp.offspring_values (hr i).2.2 (hr j).2.2 (hk i) (hg i).2.2.2.2.1 hn
    (hp.complete_le 2 ((NNReal.coe_le_coe.2 htH).trans_lt hs))

end CriticalFK.P474
