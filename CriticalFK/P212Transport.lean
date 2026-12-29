import CriticalFK.S10DefsCapture

/-! P212: transport of compact tests and of small cut domains through a Jordan chart. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P212
open S10

/-- The pull-back of a compact set of the open image is a compact set of the open disk. -/
theorem pull_compact {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U) {K : Set ℂ}
    (hK : IsCompact K) (hKU : K ⊆ points U) :
    IsCompact (closure D ∩ f ⁻¹' K) ∧ closure D ∩ f ⁻¹' K ⊆ D := by
  obtain ⟨-, -, -, hb, hc, hi⟩ := hf
  have hcl : IsCompact (closure D) := Metric.isBounded_ball.isCompact_closure
  refine ⟨hcl.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed)
    inter_subset_left, fun z hz => ?_⟩
  obtain ⟨w, hw, he⟩ := hb.surjOn (hKU hz.2)
  exact hi (subset_closure hw) hz.1 he ▸ hw

theorem image_inter_eq {f : ℂ → ℂ} {K T : Set ℂ} (hT : T ⊆ closure D) :
    f '' T ∩ K = f '' (T ∩ (closure D ∩ f ⁻¹' K)) := by
  ext w
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hK⟩
    exact ⟨z, ⟨hz, hT hz, hK⟩, rfl⟩
  · rintro ⟨z, ⟨hz, -, hK⟩, rfl⟩
    exact ⟨⟨z, hz, rfl⟩, hK⟩

/-- Compact stabilization in the disk gives it in every Jordan chart. -/
theorem chart_stabilization {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U)
    {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}
    (hT : ∀ n, testedFullTrace d c x y h n ⊆ closure D)
    (hA : drawnHalfLayers dWin c h 2 ⊆ closure D) (hs : CompactStabilization d c x y h) :
    ChartCompactStabilization f U d c x y h := by
  intro K hK hKU
  obtain ⟨h1, h2⟩ := pull_compact hf hK hKU
  obtain ⟨N, hN⟩ := hs _ h1 h2
  exact ⟨N, fun n hn => by rw [image_inter_eq (hT n), image_inter_eq hA, hN n hn]⟩

/-- A map which is continuous on the closed disk sends small sets to small sets. -/
theorem small_image {f : ℂ → ℂ} (hf : ContinuousOn f (closure D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ S ⊆ closure D, Metric.diam S < δ → Metric.diam (f '' S) < ε := by
  have hu := Metric.isBounded_ball.isCompact_closure.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, h0, hδ⟩ := Metric.uniformContinuousOn_iff.1 hu (ε / 2) (half_pos hε)
  refine ⟨δ, h0, fun S hS hd => ?_⟩
  refine (Metric.diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  have hb : Bornology.IsBounded S := Metric.isBounded_ball.closure.subset hS
  exact (hδ z (hS hz) w (hS hw) ((Metric.dist_le_diam_of_mem hb hz hw).trans_lt hd)).le

/-- The mesh of the uncaptured negative cuts in a chart. -/
theorem chart_mesh {f : ℂ → ℂ} {U : Window} (hf : JordanConformalMap f U)
    {d : S04.DiskState} {c : ℝ} {x : ℂ} {y : ℕ → ℂ} {h : Fld dWin}
    (hD : ∀ j i b, (fullFanBranch d c x (y j) h).exploration.offspring i = some b →
      childDomain b ⊆ D)
    (hm : UncapturedMesh d c x y h) : ChartUncapturedMesh f d c x y h := by
  intro ε hε
  obtain ⟨δ, h0, hδ⟩ := small_image hf.2.2.2.2.1 hε
  obtain ⟨N, hN⟩ := hm δ h0
  exact ⟨N, fun n hn j hj i b hb hu ho =>
    hδ _ (closure_mono (hD j i b hb)) (hN n hn j hj i b hb hu ho)⟩

end CriticalFK.P212
