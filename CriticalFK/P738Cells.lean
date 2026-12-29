import CriticalFK.P221PlaneCells
import CriticalFK.P221PlaneComp
import CriticalFK.P215ParentCells

/-! The cells of the asymmetric layer on a wall side, read in finite
coordinates. The side may contain the pole. -/
set_option autoImplicit false
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
  (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace)
  {W P : S10.Wall} (hW : W.Valid) {s r : Side}
  (hP : EnclosingParent S (W.side s) P r)
  (hNC : ∀ V, Occurs S V → NoCrossing W V) {A : Layer}
  (hA : (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole} = pt '' A.trace)
include hS hp hW hA

/-- A hole of the parent inside the side is a cell. -/
theorem hole_cell {V : S10.Wall} (hV : DirectChild S P r V) {t : Side}
    (ht : V.side t ⊆ P.side r) (hin : V.side t ⊆ W.side s) :
    ∃ i, CellIndex (sideWindow W s) A i ∧ sideWindow V t = cell (sideWindow W s) A i := by
  have hVv := P202.valid_of hS hV.1
  have hc := connected_of_dirichlet (P220.sideWindow_dirichlet hVv (hp V hV.1) t)
  have hsub : points (sideWindow V t) ⊆ points (sideWindow W s) := by
    rw [P209.points_sideWindow hVv, P209.points_sideWindow hW]
    exact preimage_mono hin
  refine P211.is_cell hc.nonempty hc.isPreconnected hsub ?_ ?_
  · refine disjoint_left.mpr fun z hz hzA => ?_
    rw [P209.points_sideWindow hVv] at hz
    have hh := (hA.symm ▸ P211.pt_mem.mpr hzA :
      pt z ∈ (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole})
    rcases hh.1.2 with hh | hh
    · exact hh.2 (mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hV,
        mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, hz⟩⟩⟩⟩)
    · exact disjoint_left.mp (P202.side_disj hW s) (hin hz) hh
  · intro z hz
    have hzV : pt z ∈ V.loop.trace := by rwa [finite_frontier_side hVv t] at hz
    apply P211.pt_mem.mp
    rw [← hA]
    exact ⟨⟨closure_mono hin ((P209.sides hVv t).clA hzV),
      Or.inl (P202.trace_sub_sideCarpet hS hV hzV)⟩, OnePoint.coe_ne_infty z⟩

include hP hNC

omit hp hA in
theorem hole_side {V : S10.Wall} (hV : DirectChild S P r V) {t : Side}
    (ht : V.side t ⊆ P.side r) {x : Sph} (hxV : x ∈ closure (V.side t)) (hxW : x ∈ W.side s) :
    V.side t ⊆ W.side s := by
  have hPv := P202.valid_of hS hP.1
  have hVv := P202.valid_of hS hV.1
  have hne : V.loop ≠ P.loop := by
    intro he
    obtain ⟨y, hy⟩ := (P202.trace_connected hVv).nonempty
    exact disjoint_left.mp (P202.side_disj hPv r) (hV.2.1 hy) (he ▸ hy)
  rcases P209.enc_hole hS hW hP.1 ((P209.enc_iff hS hW hP.1).mp hP)
    hNC ⟨hV.1, hne, ht⟩ with h | h
  · exact h
  · exact False.elim (disjoint_left.mp
      ((P209.sides hW s).disj.closure_right (P209.sides hW s).openA) hxW (closure_mono h hxV))

/-- The cell at an interior contact with a direct child of the parent. -/
theorem parent_child_plane {V : S10.Wall} (hV : DirectChild S P r V) {x : Sph}
    (hxV : x ∈ V.loop.trace) (hxW : x ∈ W.side s) :
    ∃ t i, CellIndex (sideWindow W s) A i ∧ sideWindow V t = cell (sideWindow W s) A i := by
  obtain ⟨t, ht⟩ := P211.exists_inner hS (P202.valid_of hS hP.1) hV
  obtain ⟨i, hi⟩ := hole_cell hS hp hW hA hV ht (hole_side hS hW hP hNC hV ht
    ((P209.sides (P202.valid_of hS hV.1) t).clA hxV) hxW)
  exact ⟨t, i, hi⟩

/-- Every cell is a side of a wall. -/
theorem parent_cell_plane {n : ℕ} (hn : CellIndex (sideWindow W s) A n) :
    PlanarWallSide S (cell (sideWindow W s) A n) := by
  have hz := P211.cell_nonempty hn
  have h1 := P214.cell_subset (sideWindow W s) A n hz
  have h3 : pt (rationalPoint n) ∈ W.side s := by
    have := h1.1
    rwa [P209.points_sideWindow hW] at this
  have h2 : pt (rationalPoint n) ∉ sideCarpet S P r := fun h =>
    h1.2 (P211.pt_mem.mp (hA ▸ ⟨⟨subset_closure h3, Or.inl h⟩, OnePoint.coe_ne_infty _⟩))
  have h4 : pt (rationalPoint n) ∈
      ⋃ V, ⋃ (_ : DirectChild S P r V), ⋃ t, ⋃ (_ : V.side t ⊆ P.side r), V.side t := by
    by_contra h
    exact h2 ⟨hP.2.1 (subset_closure h3), h⟩
  simp only [mem_iUnion, exists_prop] at h4
  obtain ⟨V, hV, t, ht, hzV⟩ := h4
  obtain ⟨m, _, he⟩ := hole_cell hS hp hW hA hV ht
    (hole_side hS hW hP hNC hV ht (subset_closure hzV) h3)
  have h5 : rationalPoint n ∈ points (sideWindow V t) := by
    rw [P209.points_sideWindow (P202.valid_of hS hV.1)]
    exact hzV
  obtain rfl := P202.cell_unique hz (he ▸ h5)
  exact ⟨V, hV.1, t, he.symm⟩
end

/-- A contact of a wall with the frontier of a window which is its side. -/
theorem mem_closure_side {V : S10.Wall} (hV : V.Valid) {t : Side} {E : Window}
    (he : sideWindow V t = E) {z : ℂ} (hz : pt z ∈ V.loop.trace) : z ∈ closure (points E) := by
  rw [← he]
  apply frontier_subset_closure
  rw [finite_frontier_side hV t]
  exact hz

/-- Full cells pass to a node whose full layer is a part of the full layer. -/
theorem planarFullCells_under {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {R N : HalfNode} (hR : PlanarFullCells S R) (hU : P211.Under R N)
    (hsub : points N.domain ⊆ points R.domain) (hn : PlaneTwo N) : PlanarFullCells S N := by
  intro V hV z hz hzF hzV
  obtain ⟨t, i, hi, he⟩ := hR V hV z (hsub hz) (hU.sub hzF) hzV
  have hzE := mem_closure_side (P202.valid_of hS hV) he.symm hzV
  obtain ⟨j, hj, hej⟩ := hU.down i hi
    (P215.cell_inside_of_contact hi (hn.F.frontier.trans hU.sub) hz hzE)
  exact ⟨t, j, hj, hej ▸ he⟩

theorem under_step_plane {R N : HalfNode} (h : P211.Under R N) (hc : P211.Comp2 N)
    (hk : ∀ j, CellIndex N.domain (P211.HL N) j → PlaneTwo (P211.ch N j) ∧
      ∀ i, CellIndex (P211.ch N j).domain (P211.HL (P211.ch N j)) i →
        (P211.ch (P211.ch N j) i).mean = N.mean → PlaneTwo (P211.ch (P211.ch N j) i))
    {j i : ℕ} (hj : CellIndex N.domain (P211.HL N) j)
    (hi : CellIndex (P211.ch N j).domain (P211.HL (P211.ch N j)) i)
    (hm : (P211.ch (P211.ch N j) i).mean = N.mean) :
    P211.Under R (P211.ch (P211.ch N j) i) where
  sub := (plane_ret_sub_full hc hj hi hm).trans h.sub
  up n hn := by
    obtain ⟨m, hm1, e⟩ := plane_ret_cell hc hk hj hi hm hn
    obtain ⟨l, hl, e'⟩ := h.up m hm1
    exact ⟨l, hl, e.trans e'⟩
  down m hm1 hs := by
    have hK : points (P211.ch (P211.ch N j) i).domain ⊆ points N.domain :=
      Subset.trans (P202.cell_le' _ _ _) (P202.cell_le' _ _ _)
    obtain ⟨n, hn, e⟩ := h.down m hm1 (hs.trans hK)
    rw [e] at hs
    obtain ⟨l, hl, e'⟩ := plane_in_ret hc hk hj hi hm hn hs
    exact ⟨l, hl, e.trans e'⟩

end CriticalFK.P738
