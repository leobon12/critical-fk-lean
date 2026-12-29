import CriticalFK.P215SweepCover
import CriticalFK.P215LocalGeometry

/-! Forward graph-ball inclusion from actual wall coverage. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem drawn_subset_of_cover {U : Window} {c : ℝ} {h : Fld U} {G : WallGraph}
    (hb : Bornology.IsBounded (points U)) (hg : SweepGood (rootNode U c h))
    (hz : pt '' drawnHalfLayers U c h 0 = graphBall G 0)
    (hc : ∀ j, IsCompact (graphBall G j))
    (hv : ∀ a : List ℕ, (sweepNode U c h a).present = true →
      (sweepNode U c h a).active = true → NodeWallCover G (sweepNode U c h a)) :
    ∀ j, pt '' drawnHalfLayers U c h j ⊆ graphBall G j := by
  intro j
  induction j with
  | zero => exact hz.subset
  | succ j ih =>
    apply (image_closure_subset_closure_image P211.cont_pt).trans
    apply closure_minimal _ (hc (j + 1)).isClosed
    rintro x ⟨z, hz' | hz', rfl⟩
    · apply graphBall_mono G (Nat.zero_le (j + 1))
      rw [← hz, drawnHalfLayers_zero]
      exact ⟨z, hz', rfl⟩
    · obtain ⟨a, ha, hza⟩ := mem_iUnion₂.1 hz'
      obtain ⟨hpa, hza⟩ := mem_iUnion.1 hza
      by_cases hal : a.length < j
      · exact graphBall_mono G (Nat.le_succ j)
          (ih ⟨z, drawn_contains_layer hal hpa.1 hpa.2 hza, rfl⟩)
      have hal : a.length = j := by omega
      have hf : frontier (onSphere (sweepNode U c h a).domain) ⊆ graphBall G j := by
        rw [P211.frontier_onSphere (hb.subset (P214.sweepNode_domain_subset_root U c h a))]
        have hfd := node_frontier_drawn hg hpa.1
        rw [hal] at hfd
        exact (image_mono hfd).trans ih
      by_cases hzN : z ∈ points (sweepNode U c h a).domain
      · obtain ⟨L, hL, hsub, hzL, ht⟩ := hv a hpa.1 hpa.2 z hzN hza
        exact (mem_graphBall_iff G (j + 1) (pt z)).2
          ⟨L, hL, distance_le_of_touch hL (ht.mono (inter_subset_inter_right _ hf)), hzL⟩
      · have hgz := (hg a hpa.1 hpa.2).closure hza
        exact graphBall_mono G (Nat.le_succ j) (hf (P212.frontier_pt
          (P211.mem_front hgz hzN)))

theorem sweep_drawn_subset {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
    (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
    {P : S10.Wall} {r : Side} (hP : EnclosingParent (walls true J) (W.side s) P r)
    {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) (P211.sg b) (baseField J W s)).trace) :
    ∀ j, pt '' drawnHalfLayers (sideWindow W s) (baseMean W s) (baseField J W s) j ⊆
      graphBall (graphAt J W s) j := by
  have hg : SweepGood (P211.sideNode J W s) := by
    unfold SweepGood
    intro a
    dsimp only
    intro hp hl
    exact (C.nice false W hW s hs a hp hl).two.A
  have hr := graph_regular_of_valid (G := graphAt J W s) hW (C.val false) (C.val true)
  exact drawn_subset_of_cover hs.2 hg
    (drawnHalfLayers_zero_eq_base (P202.valid_of (C.val false) hW) hs.2)
    (fun j => (compact_short_of_simple_null_family hr.1 hr.2 j).1)
    (sweep_node_cover C hW hs hP hA)

end CriticalFK.P215
