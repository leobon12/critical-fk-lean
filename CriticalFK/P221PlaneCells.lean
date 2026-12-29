import CriticalFK.P221PlaneFrontiers

/-! Wall-side recognition in finite coordinates. A side containing the pole
is represented by its planar window, not by an equality with its spherical
image (which omits the pole). -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def PlanarWallSide (S : WallSystem) (E : Window) : Prop :=
  ∃ V, Occurs S V ∧ ∃ t, E = sideWindow V t

theorem planarWallSide_frontier {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace)
    {E : Window} (hE : PlanarWallSide S E) :
    ∃ V, Occurs S V ∧ V.loop.trace = pt '' frontier (points E) := by
  obtain ⟨V, hV, t, rfl⟩ := hE
  exact ⟨V, hV, side_trace_eq_planar_frontier (P202.valid_of hS hV) (hp V hV) t⟩

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
  (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace)
  {W : S10.Wall} (hW : W.Valid) {s : Side} {A : Layer}
  (hA : pt '' A.trace = sideCarpet S W s \ {pole})
include hS hp hW hA

theorem child_cell_all_sides {V : S10.Wall} (h : DirectChild S W s V)
    {t : Side} (ht : V.side t ⊆ W.side s) :
    ∃ n, CellIndex (sideWindow W s) A n ∧
      sideWindow V t = cell (sideWindow W s) A n := by
  have hV := P202.valid_of hS h.1
  have hc := connected_of_dirichlet (P220.sideWindow_dirichlet hV (hp V h.1) t)
  have hsub : points (sideWindow V t) ⊆ points (sideWindow W s) := by
    rw [P209.points_sideWindow hV, P209.points_sideWindow hW]
    exact preimage_mono ht
  refine P211.is_cell hc.nonempty hc.isPreconnected hsub ?_ ?_
  · refine disjoint_left.mpr fun z hz hzA => ?_
    have hzC : pt z ∈ sideCarpet S W s :=
      (hA ▸ (P211.pt_mem.mpr hzA) : pt z ∈ sideCarpet S W s \ {pole}).1
    apply hzC.2
    simp only [mem_iUnion, exists_prop]
    rw [P209.points_sideWindow hV] at hz
    exact ⟨V, h, t, ht, hz⟩
  · intro z hz
    have hzV : pt z ∈ V.loop.trace := by
      rwa [finite_frontier_side hV t] at hz
    have hzC : pt z ∈ sideCarpet S W s \ {pole} :=
      ⟨P202.trace_sub_sideCarpet hS h hzV, OnePoint.coe_ne_infty z⟩
    rw [← hA] at hzC
    exact P211.pt_mem.mp hzC

theorem cell_child_all_sides {n : ℕ} (hn : CellIndex (sideWindow W s) A n) :
    ∃ V t, DirectChild S W s V ∧ V.side t ⊆ W.side s ∧
      sideWindow V t = cell (sideWindow W s) A n := by
  have hz := P211.cell_nonempty hn
  have h1 := P214.cell_subset (sideWindow W s) A n hz
  have h2 : pt (rationalPoint n) ∉ sideCarpet S W s := fun h =>
    h1.2 (P211.pt_mem.mp (hA ▸ ⟨h, OnePoint.coe_ne_infty _⟩))
  have h3 : pt (rationalPoint n) ∈ W.side s := by
    have := h1.1
    rwa [P209.points_sideWindow hW] at this
  have h4 : pt (rationalPoint n) ∈
      ⋃ V, ⋃ (_ : DirectChild S W s V), ⋃ t, ⋃ (_ : V.side t ⊆ W.side s), V.side t := by
    by_contra h
    exact h2 ⟨subset_closure h3, h⟩
  simp only [mem_iUnion, exists_prop] at h4
  obtain ⟨V, hV, t, ht, hzV⟩ := h4
  obtain ⟨m, hm, he⟩ := child_cell_all_sides hS hp hW hA hV ht
  have h5 : rationalPoint n ∈ points (sideWindow V t) := by
    rw [P209.points_sideWindow (P202.valid_of hS hV.1)]
    exact hzV
  obtain rfl := P202.cell_unique hz (he ▸ h5)
  exact ⟨V, t, hV, ht, he⟩

theorem cell_planarWallSide {n : ℕ} (hn : CellIndex (sideWindow W s) A n) :
    PlanarWallSide S (cell (sideWindow W s) A n) := by
  obtain ⟨V, t, hV, _, he⟩ := cell_child_all_sides hS hp hW hA hn
  exact ⟨V, hV.1, t, he.symm⟩
end

def PlanarFullCells (S : WallSystem) (N : HalfNode) : Prop :=
  ∀ V, Occurs S V → ∀ z ∈ points N.domain,
    z ∈ (P211.FF N).trace → pt z ∈ V.loop.trace →
    ∃ t i, CellIndex N.domain (P211.FF N) i ∧
      cell N.domain (P211.FF N) i = sideWindow V t

theorem planarFullCells_of_carpet {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) (hp : ∀ V, Occurs S V → pole ∉ V.loop.trace)
    {P : S10.Wall} (hP : Occurs S P) {s : Side} {N : HalfNode}
    (hd : N.domain = sideWindow P s)
    (hc : pt '' (P211.FF N).trace = sideCarpet S P s \ {pole}) :
    PlanarFullCells S N := by
  intro V hV z hz hzF hzV
  have hPv := P202.valid_of hS hP
  have hzP : pt z ∈ P.side s := by
    rw [hd, P209.points_sideWindow hPv] at hz
    exact hz
  have hdir := P215.direct_of_carpet_point hS hP hV hzV hzP
    ((hc ▸ P211.pt_mem.mpr hzF : pt z ∈ sideCarpet S P s \ {pole}).1)
  obtain ⟨t, ht⟩ := P211.exists_inner hS hPv hdir
  obtain ⟨i, hi, he⟩ := child_cell_all_sides hS hp hPv hc hdir ht
  exact ⟨t, i, hd.symm ▸ hi, by rw [hd, ← he]⟩

end CriticalFK.P221
