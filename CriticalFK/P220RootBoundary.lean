import CriticalFK.P220ShieldInterface
import CriticalFK.P214Sweep

/-! A root-wall point cannot be hidden by the internal-caller alternative.
This is a deterministic test of the caller and shield interfaces. -/
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem side_disjoint_trace (W : S10.Wall) (s : Side) :
    Disjoint W.loop.trace (W.side s) := by
  apply disjoint_left.mpr
  intro x hx hs
  cases s with
  | left => exact (connectedComponentIn_subset _ _ hs) hx
  | right => exact hs.1 hx

theorem caller_domain_in_side (d : DepthReader) (J : S10.AuxiliaryField)
    (root n : ℕ) (s : Side) (a : List ℕ) :
    onSphere (callerFrom d J root n s a).node.domain ⊆
      (S10.selectedWall (comparisonWalls J) n).side s := by
  rintro _ ⟨z, hz, rfl⟩
  have hz' := P214.sweepNode_domain_subset_root
    (S10.sideWindow (S10.selectedWall (comparisonWalls J) n) s)
    _ _ a hz
  exact (interior_subset hz' : z ∈ pt ⁻¹' ((S10.selectedWall (comparisonWalls J) n).side s))

theorem canonicalCaller_disjoint_root {d : DepthReader} {J : S10.AuxiliaryField}
    {root : ℕ} {C : UnroutedCaller} (h : CanonicalCaller d J root C) :
    Disjoint (wallTrace (comparisonWalls J) root) (onSphere C.node.domain) := by
  obtain ⟨n, s, a, W, hn, hp, hr, rfl, hlive⟩ := h
  have he : S10.selectedWall (comparisonWalls J) n = W := by
    simp [S10.selectedWall, hn]
  have hsub := caller_domain_in_side d J root n s a
  rw [he] at hsub
  apply Disjoint.mono_right hsub
  rcases hr with rfl | hr
  · simpa only [wallTrace, hn] using side_disjoint_trace W s
  · exact hr

theorem not_commonInternalAt_on_root {d : DepthReader} {J : ExtensionArray}
    {roots : ℕ → ℕ} {U : Window} {z : ℂ} {s : ℕ}
    (hz : pt z ∈ wallTrace (comparisonWalls (J s)) (roots s)) :
    ¬ CommonInternalAt d J roots U z := by
  rintro ⟨C, hC, hsame⟩
  exact disjoint_left.mp (canonicalCaller_disjoint_root (hC s).1)
    hz ⟨z, (hC s).2.1, rfl⟩

/-- If even one sampled root meets the observation compact set, the
construction's occupied-slot conclusion applies to every copy and slot. -/
theorem L6_10_root_reachability_of (hS : S11.L6_10_shields_repaired) :
    ForComparisons fun d J roots K U =>
      (∃ z ∈ K, ∃ s, pt z ∈ wallTrace (comparisonWalls (J s)) (roots s)) →
        ∀ s i, (comparisonWalls (J s) i).isSome →
          d (comparisonWalls (J s)) (roots s) i < ⊤ := by
  intro d hd K U p q hb κ hκ
  filter_upwards [hS d hd K U p q hb κ hκ] with x hx
  filter_upwards [hx] with J hJ
  rintro roots hr ⟨z, hz, s, hs⟩
  rcases hJ roots hr z hz with hi | ⟨V, B, A, hA, hf⟩
  · exact (not_commonInternalAt_on_root hs hi).elim
  · exact (reachableShieldAt_of_constructed hA hf).2

theorem E6_4_bounds_on_root_of (hS : S11.L6_10_shields_repaired) :
    ForComparisons fun d J roots K U =>
      (∃ z ∈ K, ∃ s, pt z ∈ wallTrace (comparisonWalls (J s)) (roots s)) →
      ∀ z ∈ K, ∀ V B shields, ShieldAt d J roots U z V B shields →
        ∀ H ∈ shields, ∀ s, DepthFormula (comparisonWalls (J s))
          (d (comparisonWalls (J s)) (roots s)) (H.at s) := by
  intro d hd K U p q hb κ hκ
  filter_upwards [L6_10_root_reachability_of hS d hd K U p q hb κ hκ] with x hx
  filter_upwards [hx] with J hJ
  intro roots hr ht z hz V B A hA H hH s
  exact depthFormula_of_reachableShieldAt hd ⟨hA, hJ roots hr ht⟩ hH s

end CriticalFK.P220
