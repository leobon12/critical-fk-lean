import CriticalFK.P1082Trees

/-! Two independent geometric pieces of deterministic common-cell extraction.
The original STAR comparison is already handled by P1082Outline. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P1082
open S10 P801

/-- Baire construction in one abstract tree. Intersect the open dense
unions of depth-n cells in the open root. Their points have unique branches;
shrinkage then makes the cells a basis. Following positive children gives
arbitrarily high cells in every open set. Intersect their open unions too.
Use dense_iInter_of_isOpen in the root subtype and transport the G-delta
back to the sphere. -/
def Gap1 : Prop :=
  ∀ D : JordanHierarchy,
    (∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap) →
    ∃ G : Set ST3.Sphere, IsGδ G ∧ G ⊆ D.tree.domain [] ∧
      D.tree.domain [] ⊆ closure G ∧ ∀ z ∈ G, Nonempty (TreeBranch D z)

/-- Immediate addressed children are physical DirectChild walls. Use
SideTree's reverse clause for a purported intervening wall. Sibling closure
separation implies that intersecting active cells have comparable suffix
addresses; child_closure and frontierA exclude strict intermediate depth.
P38.SeparatedDomainTree.frontiers_disjoint identifies equal boundaries. -/
def Gap2 : Prop := TreeChildren

theorem dense_sides {W : S10.Wall} (hW : W.Valid) :
    Dense (W.side Side.left ∪ W.side Side.right) := by
  have hs := P209.sides hW Side.left
  change Dense (W.left ∪ W.right)
  rw [(P209.wall_sides hW).union]
  apply interior_eq_empty_iff_dense_compl.mp
  rw [← hs.frontierA, ← frontier_compl]
  exact interior_frontier hs.openA.isClosed_compl

theorem denseBranches_of_parts (h1 : Gap1) (h2 : Gap2)
    {p : Bool} {h : PlaneField} {S : WallSystem} (hv : ValidSystem p S)
    (hg : SphericalHierarchy h S) (hne : ∃ W, Occurs S W) : DenseBranches h S := by
  obtain ⟨W, hW⟩ := hne
  obtain ⟨D, hD, _, hsignD⟩ := hg.2 W hW Side.left
  obtain ⟨E, hE, _, hsignE⟩ := hg.2 W hW Side.right
  have hpD : ∀ a, D.tree.active a → ∃ i, D.tree.active (i :: a) ∧
      D.height (i :: a) = D.height a + 2 * heightGap := by
    intro a ha
    obtain ⟨i, hi, he⟩ := (hsignD a ha 1 (Or.inl rfl)).nonempty
    exact ⟨i, hi, by simpa only [one_mul] using he⟩
  have hpE : ∀ a, E.tree.active a → ∃ i, E.tree.active (i :: a) ∧
      E.height (i :: a) = E.height a + 2 * heightGap := by
    intro a ha
    obtain ⟨i, hi, he⟩ := (hsignE a ha 1 (Or.inl rfl)).nonempty
    exact ⟨i, hi, by simpa only [one_mul] using he⟩
  obtain ⟨G, hG, _, hdG, hBG⟩ := h1 D hpD
  obtain ⟨H, hH, _, hdH, hBH⟩ := h1 E hpE
  have hd : Dense (G ∪ H) := by
    apply dense_closure.mp
    apply (dense_sides (hv.1 W hW).1).mono
    apply union_subset
    · rw [← hD.1]
      exact hdG.trans (closure_mono subset_union_left)
    · rw [← hE.1]
      exact hdH.trans (closure_mono subset_union_right)
  refine ⟨G ∪ H, hG.union hH, hd, ?_⟩
  intro z hz
  rcases hz with hz | hz
  · obtain ⟨A⟩ := hBG z hz
    exact physical_branch h2 hv hW hD A
  · obtain ⟨A⟩ := hBH z hz
    exact physical_branch h2 hv hW hE A

/-- Exact original target, using only the two independent geometric gaps. -/
theorem Gap3_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P1014.Gap3 := by
  apply Gap3_outline
  intro p h S hv hg hn
  exact denseBranches_of_parts h1 h2 hv hg hn

end CriticalFK.P1082
