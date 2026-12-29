import CriticalFK.F06GridOuterArcs

/-! # Every grid edge is contained in a shared boundary arc -/

namespace CriticalFK.F06.Grid

open Set Function Topology MoT.Top.Moore

theorem horizontal_cell_frontiers {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (c d : Cell n) (hcol : c.1 = d.1) (hrow : (c.2 : ℕ)+1 = d.2) :
    frontier (cellFace a h c) ∩ frontier (cellFace a h d) =
      edgeSet a h (.inl (c.1,c.2.succ)) := by
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  dsimp at hcol hrow
  subst k
  have hl : (l : ℝ) = (j : ℝ)+1 := by exact_mod_cast hrow.symm
  simp only [cellFace,edgeSet,source,target,point,Fin.val_castSucc,Fin.val_succ,
    Nat.cast_add,Nat.cast_one,hl]
  exact horizontal_rectangle_frontiers (by linarith) (by linarith) (by linarith)

theorem vertical_cell_frontiers {n : ℕ} (a : ℝ) {h : ℝ} (hh : 0 < h)
    (c d : Cell n) (hcol : (c.1 : ℕ)+1 = d.1) (hrow : c.2 = d.2) :
    frontier (cellFace a h c) ∩ frontier (cellFace a h d) =
      edgeSet a h (.inr (c.1.succ,c.2)) := by
  rcases c with ⟨i,j⟩
  rcases d with ⟨k,l⟩
  dsimp at hcol hrow
  subst l
  have hk : (k : ℝ) = (i : ℝ)+1 := by exact_mod_cast hcol.symm
  simp only [cellFace,edgeSet,source,target,point,Fin.val_castSucc,Fin.val_succ,
    Nat.cast_add,Nat.cast_one,hk]
  exact vertical_rectangle_frontiers (by linarith) (by linarith) (by linarith)

theorem edge_shared_arc {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {h : ℝ} (hh : 0 < h)
    (e : Edge n) : ∃ f g : FaceIndex n, ∃ v w : Vertex n,
      IsArc (faceBoundary a h f ∩ faceBoundary a h g) (point a h v) (point a h w) ∧
      edgeSet a h e ⊆ faceBoundary a h f ∩ faceBoundary a h g := by
  rcases e with ⟨i,j⟩ | ⟨i,j⟩
  · by_cases hj0 : (j : ℕ) = 0
    · let c : Cell n := (i,⟨0,by omega⟩)
      apply outer_edge_shared_arc hn a hh (c := c)
      · left
        congr 1
        exact Prod.ext rfl (Fin.ext hj0)
      · exact Or.inl hj0
    by_cases hjn : (j : ℕ) = n
    · let c : Cell n := (i,⟨n-1,by omega⟩)
      apply outer_edge_shared_arc hn a hh (c := c)
      · right; left
        congr 1
        exact Prod.ext rfl (Fin.ext (by dsimp [c]; omega))
      · exact Or.inr hjn
    let c : Cell n := (i,⟨(j : ℕ)-1,by omega⟩)
    let d : Cell n := (i,⟨j,by omega⟩)
    have heq : frontier (cellFace a h c) ∩ frontier (cellFace a h d) =
        edgeSet a h (.inl (i,j)) := by
      rw [horizontal_cell_frontiers a hh c d rfl (by dsimp [c,d]; omega)]
      congr 2
      exact Prod.ext rfl (Fin.ext (by dsimp [c]; omega))
    refine ⟨some c,some d,source (.inl (i,j)),target (.inl (i,j)),?_,?_⟩
    · change IsArc (frontier (cellFace a h c) ∩ frontier (cellFace a h d)) _ _
      rw [heq]
      exact edge_arc a hh.ne' _
    · change edgeSet a h (.inl (i,j)) ⊆ frontier (cellFace a h c) ∩ frontier (cellFace a h d)
      rw [heq]
  · by_cases hi0 : (i : ℕ) = 0
    · let c : Cell n := (⟨0,by omega⟩,j)
      apply outer_edge_shared_arc hn a hh (c := c)
      · right; right; left
        congr 1
        exact Prod.ext (Fin.ext hi0) rfl
      · exact Or.inl hi0
    by_cases hin : (i : ℕ) = n
    · let c : Cell n := (⟨n-1,by omega⟩,j)
      apply outer_edge_shared_arc hn a hh (c := c)
      · right; right; right
        congr 1
        exact Prod.ext (Fin.ext (by dsimp [c]; omega)) rfl
      · exact Or.inr hin
    let c : Cell n := (⟨(i : ℕ)-1,by omega⟩,j)
    let d : Cell n := (⟨i,by omega⟩,j)
    have heq : frontier (cellFace a h c) ∩ frontier (cellFace a h d) =
        edgeSet a h (.inr (i,j)) := by
      rw [vertical_cell_frontiers a hh c d (by dsimp [c,d]; omega) rfl]
      congr 2
      exact Prod.ext (Fin.ext (by dsimp [c]; omega)) rfl
    refine ⟨some c,some d,source (.inr (i,j)),target (.inr (i,j)),?_,?_⟩
    · change IsArc (frontier (cellFace a h c) ∩ frontier (cellFace a h d)) _ _
      rw [heq]
      exact edge_arc a hh.ne' _
    · change edgeSet a h (.inr (i,j)) ⊆ frontier (cellFace a h c) ∩ frontier (cellFace a h d)
      rw [heq]

end CriticalFK.F06.Grid
