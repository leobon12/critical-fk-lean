import CriticalFK.P221PlaneNear

/-! Two-step cell identities use frontier and closure bounds, not planar
simple connectivity of the cells. This version also admits exterior cells. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 P211

structure TraceBounds (V : Window) (A : Layer) : Prop where
  frontier : frontier (points V) ⊆ A.trace
  closure : A.trace ⊆ closure (points V)

structure PlaneTwo (N : HalfNode) : Prop where
  A : LayerFrame N.domain (HL N) (N.mean * heightGap)
  F : TraceBounds N.domain (FF N)

section comp
variable {N : HalfNode} (hN : PlaneTwo N) (hc : Comp2 N)
include hc

theorem plane_half_sub_full : (HL N).trace ⊆ (FF N).trace := sub_of_hit fun n h => (hc n).2 (Or.inl h)

theorem plane_child_sub_full {j : ℕ} (hj : CellIndex N.domain (HL N) j) : (HL (ch N j)).trace ⊆ (FF N).trace :=
  sub_of_hit fun n h => (hc n).2 (Or.inr ⟨j, hj, Or.inl h⟩)

theorem plane_ret_sub_full {j i : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean = N.mean) :
    (FF (ch (ch N j) i)).trace ⊆ (FF N).trace :=
  sub_of_hit fun n h => (hc n).2 (Or.inr ⟨j, hj, Or.inr ⟨i, hi, hm, h⟩⟩)

/-- What an open set must plane_avoid. -/
theorem plane_avoid (ht : ∀ j, CellIndex N.domain (HL N) j → PlaneTwo (ch N j) ∧
      ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i → (ch (ch N j) i).mean = N.mean → PlaneTwo (ch (ch N j) i))
    {j i : ℕ} {E : Set ℂ} (hE : IsOpen E) (hEK : E ⊆ points (ch (ch N j) i).domain)
    (hr : (ch (ch N j) i).mean = N.mean → Disjoint E (FF (ch (ch N j) i)).trace) :
    Disjoint E (FF N).trace := by
  have h1 : points (ch (ch N j) i).domain ⊆ points (ch N j).domain \ (HL (ch N j)).trace := P214.cell_subset _ _ _
  have h2 : points (ch N j).domain ⊆ points N.domain \ (HL N).trace := P214.cell_subset _ _ _
  refine disj_of_hit hE (fun n => (hc n).1) fun n hn => ?_
  rcases hn with hn | ⟨j', hj', hn | ⟨i', hi', hm, hn⟩⟩
  · exact not_hit (disjoint_left.2 fun z hz h => (h2 (h1 (hEK hz)).1).2 h) hn
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj; exact disjoint_left.2 fun z hz h => (h1 (hEK hz)).2 h
    · refine (closure_disj hE ?_).mono_right (ht j' hj').1.A.closure
      exact (cell_ne N.domain (HL N) hjj).mono_left (hEK.trans (h1.trans sdiff_subset))
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj
      by_cases hii : i = i'
      · subst hii; exact hr hm
      · refine (closure_disj hE ?_).mono_right ((ht j hj').2 i' hi' hm).F.closure
        exact (cell_ne (ch N j).domain (HL (ch N j)) hii).mono_left hEK
    · refine (closure_disj hE ?_).mono_right ((ht j' hj').2 i' hi' hm).F.closure
      have h3 : points (ch (ch N j') i').domain ⊆ points (ch N j').domain := P202.cell_le' _ _ _
      exact ((cell_ne N.domain (HL N) hjj).mono_left (hEK.trans (h1.trans sdiff_subset))).mono_right h3

variable (ht : ∀ j, CellIndex N.domain (HL N) j → PlaneTwo (ch N j) ∧
      ∀ i, CellIndex (ch N j).domain (HL (ch N j)) i → (ch (ch N j) i).mean = N.mean → PlaneTwo (ch (ch N j) i))
include ht

theorem plane_grand_sub (j i : ℕ) : points (ch (ch N j) i).domain ⊆ points N.domain :=
  Subset.trans (P202.cell_le' _ _ _) (P202.cell_le' _ _ _)

/-- A terminal cell is a cell of the full layer. -/
theorem plane_term_cell {j i : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean ≠ N.mean) :
    ∃ n, CellIndex N.domain (FF N) n ∧ (ch (ch N j) i).domain = cell N.domain (FF N) n :=
  is_cell ⟨_, cell_nonempty hi⟩ (cell_preconn _ _ _) (plane_grand_sub hc ht j i)
    (plane_avoid hc ht (ch (ch N j) i).domain.isOpen Subset.rfl fun h => absurd h hm)
    ((frontier_cell (ht j hj).1.A.frontier i).trans (plane_child_sub_full hc hj))

/-- The cells of the full layer of a return. -/
theorem plane_ret_cell {j i n : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hm : (ch (ch N j) i).mean = N.mean)
    (hn : CellIndex (ch (ch N j) i).domain (FF (ch (ch N j) i)) n) :
    ∃ m, CellIndex N.domain (FF N) m ∧
      cell (ch (ch N j) i).domain (FF (ch (ch N j) i)) n = cell N.domain (FF N) m := by
  have h1 := P214.cell_subset (ch (ch N j) i).domain (FF (ch (ch N j) i)) n
  exact is_cell ⟨_, cell_nonempty hn⟩ (cell_preconn _ _ _) ((h1.trans sdiff_subset).trans (plane_grand_sub hc ht j i))
    (plane_avoid hc ht (cell _ _ n).isOpen (h1.trans sdiff_subset) fun _ => disjoint_left.2 fun z hz h => (h1 hz).2 h)
    ((frontier_cell ((ht j hj).2 i hi hm).F.frontier n).trans (plane_ret_sub_full hc hj hi hm))

omit ht in
/-- A cell of the full layer lies in a cell of the second half-layer. -/
theorem plane_locate {m : ℕ} (hm : CellIndex N.domain (FF N) m) :
    ∃ j i, CellIndex N.domain (HL N) j ∧ CellIndex (ch N j).domain (HL (ch N j)) i ∧
      points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain := by
  have h1 := P214.cell_subset N.domain (FF N) m
  obtain ⟨j, hj, h2⟩ := conn_in_cell (V := N.domain) (A := HL N) ⟨_, cell_nonempty hm⟩ (cell_preconn _ _ _)
    fun z hz => ⟨(h1 hz).1, fun h => (h1 hz).2 (plane_half_sub_full hc h)⟩
  obtain ⟨i, hi, h3⟩ := conn_in_cell (V := (ch N j).domain) (A := HL (ch N j)) ⟨_, cell_nonempty hm⟩
    (cell_preconn _ _ _) fun z hz => ⟨h2 hz, fun h => (h1 hz).2 (plane_child_sub_full hc hj h)⟩
  exact ⟨j, i, hj, hi, h3⟩

theorem plane_in_term {j i m : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (hne : (ch (ch N j) i).mean ≠ N.mean)
    (hm : CellIndex N.domain (FF N) m)
    (hs : points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain) :
    cell N.domain (FF N) m = (ch (ch N j) i).domain := by
  obtain ⟨n, hn, he⟩ := plane_term_cell hc ht hj hi hne
  rw [he] at hs ⊢
  rw [P202.cell_unique (cell_nonempty hm) (hs (cell_nonempty hm))]

/-- A cell of the full layer inside a return is a cell of the full layer of the return. -/
theorem plane_in_ret {j i m : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hi : CellIndex (ch N j).domain (HL (ch N j)) i) (he : (ch (ch N j) i).mean = N.mean)
    (hm : CellIndex N.domain (FF N) m)
    (hs : points (cell N.domain (FF N) m) ⊆ points (ch (ch N j) i).domain) :
    ∃ n, CellIndex (ch (ch N j) i).domain (FF (ch (ch N j) i)) n ∧
      cell N.domain (FF N) m = cell (ch (ch N j) i).domain (FF (ch (ch N j) i)) n := by
  have h1 := P214.cell_subset N.domain (FF N) m
  obtain ⟨n, hn, h2⟩ := conn_in_cell (V := (ch (ch N j) i).domain) (A := FF (ch (ch N j) i))
    ⟨_, cell_nonempty hm⟩ (cell_preconn _ _ _)
    fun z hz => ⟨hs hz, fun h => (h1 hz).2 (plane_ret_sub_full hc hj hi he h)⟩
  obtain ⟨m', hm', he'⟩ := plane_ret_cell hc ht hj hi he hn
  refine ⟨n, hn, ?_⟩
  rw [he'] at h2 ⊢
  rw [P202.cell_unique (cell_nonempty hm) (h2 (cell_nonempty hm))]
end comp

section sel
variable {N : HalfNode} (hc : Sel N) (ht : ∀ j, CellIndex N.domain (HL N) j → PlaneTwo (ch N j))
include hc ht

theorem plane_sel_avoid {b : Bool} {j : ℕ} {E : Set ℂ} (hE : IsOpen E) (hEK : E ⊆ points (ch N j).domain)
    (hr : (ch N j).mean = N.mean + sg b → Disjoint E (FF (ch N j)).trace) : Disjoint E (AL N (sg b)).trace := by
  have h2 : points (ch N j).domain ⊆ points N.domain \ (HL N).trace := P214.cell_subset _ _ _
  refine disj_of_hit hE (fun n => (hc b n).1) fun n hn => ?_
  rcases hn with hn | ⟨j', hj', hm, hn⟩
  · exact not_hit (disjoint_left.2 fun z hz h => (h2 (hEK hz)).2 h) hn
  · refine not_hit ?_ hn
    by_cases hjj : j = j'
    · subst hjj; exact hr hm
    · exact (closure_disj hE ((cell_ne N.domain (HL N) hjj).mono_left hEK)).mono_right (ht j' hj').F.closure

theorem plane_sel_low (hN : PlaneTwo N) {b : Bool} {j : ℕ} (hj : CellIndex N.domain (HL N) j)
    (hm : (ch N j).mean ≠ N.mean + sg b) :
    ∃ n, CellIndex N.domain (AL N (sg b)) n ∧ (ch N j).domain = cell N.domain (AL N (sg b)) n :=
  is_cell ⟨_, cell_nonempty hj⟩ (cell_preconn _ _ _) (P202.cell_le' _ _ _)
    (plane_sel_avoid hc ht (ch N j).domain.isOpen Subset.rfl fun h => absurd h hm)
    ((frontier_cell hN.A.frontier j).trans (sub_of_hit fun n h => (hc b n).2 (Or.inl h)))

theorem plane_sel_high {b : Bool} {j n : ℕ} (hj : CellIndex N.domain (HL N) j) (hm : (ch N j).mean = N.mean + sg b)
    (hn : CellIndex (ch N j).domain (FF (ch N j)) n) :
    ∃ m, CellIndex N.domain (AL N (sg b)) m ∧
      cell (ch N j).domain (FF (ch N j)) n = cell N.domain (AL N (sg b)) m := by
  have h1 := P214.cell_subset (ch N j).domain (FF (ch N j)) n
  exact is_cell ⟨_, cell_nonempty hn⟩ (cell_preconn _ _ _) ((h1.trans sdiff_subset).trans (P202.cell_le' _ _ _))
    (plane_sel_avoid hc ht (cell _ _ n).isOpen (h1.trans sdiff_subset) fun _ => disjoint_left.2 fun z hz h => (h1 hz).2 h)
    ((frontier_cell (ht j hj).F.frontier n).trans (sub_of_hit fun n h => (hc b n).2 (Or.inr ⟨j, hj, hm, h⟩)))
end sel

end CriticalFK.P221
