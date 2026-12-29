import CriticalFK.P1492Setup
import CriticalFK.P1930Draw
import CriticalFK.P1281
import CriticalFK.P1491Fine
import CriticalFK.P2013Words

/-! P2013: the pieces of one drawn exploration are closed and lie in the first polygon. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2013
open I01 S03 P579 P1491

/-- One drawn exploration, with the equation for the number of slots. -/
structure Drew {n : ℕ+} {M : ST1.Decorated n} (G : DrawnTrace M) : Prop where
  drawn : Drawn G
  last : G.last = G.state G.trace.steps.length
  zero : (G.state 0).filling.1 = G.trace.perimeter

theorem Drew.fill {n : ℕ+} {M : ST1.Decorated n} {G : DrawnTrace M} (h : Drew G) {u : ℕ} (hu : u ≤ G.trace.steps.length) :
    ((G.state u).filling.1 : ℤ) = G.trace.perimeter + G.trace.path u 0 + G.trace.path u 1 := by
  have := (h.drawn.2.1 u hu).2
  unfold SegmentTrace.height SegmentTrace.floor at this
  linarith

theorem drew_main {red : Bool} {y : TargetedSample} {J : JoinedDisk y.main.1 y.main.2} (hJ : Coloured.joinedAt red y.main.2 = some J) :
    Drew (drawnMain red y J) := by
  have hg : P506.DiskGeometry (Coloured.interiorAt red J) := P1281.Gap1_of red _ _ J (P1491.joinedAt_exact hJ)
  have hf : (Coloured.interiorAt red J).filling = y.main := rfl
  have hR : Runs (Coloured.interiorAt red J).filling y.trace.steps y.trace.survivor := by
    rw [hf]; exact P1930.trace_runs _ _ _
  obtain ⟨w, h0, hl, -, hD⟩ := P1492.drawn_walk hg hR (by rw [hf]; rfl)
  exact ⟨hD, hl, by rw [show (drawnMain red y J).state 0 = Coloured.interiorAt red J from h0, hf]; rfl⟩

section Pieces
variable {n : ℕ+} {M : ST1.Decorated n} {G : DrawnTrace M} (h : Drew G)
include h

theorem Drew.nest {u v : ℕ} (huv : u ≤ v) (hv : v ≤ G.trace.steps.length) : (G.state v).cell ⊆ (G.state u).cell := by
  induction v, huv using Nat.le_induction with
  | base => exact Subset.rfl
  | succ v _ ih =>
    refine Subset.trans ?_ (ih (by omega))
    rw [h.drawn.2.2.2.1 v (by omega)]; exact subset_union_right

theorem Drew.child_sub {u : ℕ} (hu : u < G.trace.steps.length) : (G.child u).cell ⊆ (G.state 0).cell := by
  refine Subset.trans ?_ (h.nest (Nat.zero_le u) hu.le)
  rw [h.drawn.2.2.2.1 u hu]; exact fun _ hx => .inl (.inr hx)

theorem Drew.exposed_sub {u : ℕ} (hu : u < G.trace.steps.length) : G.exposed u ⊆ (G.state 0).cell := by
  refine Subset.trans ?_ (h.nest (Nat.zero_le u) hu.le)
  rw [h.drawn.2.2.2.1 u hu]; exact fun _ hx => .inl (.inl hx)

theorem Drew.near_sub {e : PassageCase} {r P : ℝ} (hc : helperInner e r ≤ G.trace.steps.length) :
    nearStart e r P G ⊆ (G.state 0).cell := by
  have hs : ∀ (u) (S : Set ℤ), u ≤ G.trace.steps.length → G.frontier u S ⊆ (G.state 0).cell := fun u S hu =>
    iUnion₂_subset fun i _ => (P1487.slotTrace_cell _ i).trans (h.nest (Nat.zero_le u) hu)
  refine union_subset (union_subset (iUnion₂_subset fun u hu => ?_) (iUnion₂_subset fun u hu => ?_))
    (union_subset (hs _ _ (Nat.zero_le _)) (hs _ _ hc))
  · exact h.exposed_sub (lt_of_lt_of_le hu hc)
  · exact h.child_sub (lt_of_lt_of_le hu hc)

theorem Drew.far_sub {e : PassageCase} {r : ℝ} : farStart e r G ⊆ (G.state 0).cell := by
  refine union_subset (iUnion₂_subset fun u hu => ?_) (union_subset (iUnion₂_subset fun u hu => ?_) ?_)
  · exact h.exposed_sub hu.2
  · exact h.child_sub hu.2
  · rw [h.last]; exact h.nest (Nat.zero_le _) le_rfl
end Pieces

end CriticalFK.P2013
