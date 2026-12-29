import CriticalFK.P215SweepCover

/-! Recognition of full-layer cells from one interior wall contact. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem direct_of_carpet_point {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) {P V : S10.Wall} (hP : Occurs S P) (hV : Occurs S V)
    {s : Side} {x : Sph} (hxV : x ∈ V.loop.trace) (hxP : x ∈ P.side s)
    (hxC : x ∈ sideCarpet S P s) : DirectChild S P s V := by
  have hn : V.loop ≠ P.loop := fun he =>
    disjoint_left.mp (P202.side_disj (P202.valid_of hS hP) s) hxP (he ▸ hxV)
  refine ⟨hV, P202.sub_side (P202.valid_of hS hP)
    (P202.trace_connected (P202.valid_of hS hV)).isPreconnected
    (P202.disj_of hS hV hP hn) ⟨x, hxV, hxP⟩, ?_⟩
  rintro ⟨Q, hQ, hQV, hQP, t, hVQ, ht⟩
  rw [P209.sideCarpet_eq hS hP] at hxC
  apply hxC.2
  refine ⟨Q, t, ⟨hQ, ?_, ht⟩, hVQ hxV⟩
  intro he
  obtain ⟨y, hy⟩ := (P202.trace_connected (P202.valid_of hS hQ)).nonempty
  exact disjoint_left.mp (P202.side_disj (P202.valid_of hS hP) s) (hQP hy) (he ▸ hy)

def FullCells (S : WallSystem) (N : HalfNode) : Prop :=
  ∀ V, Occurs S V → ∀ z ∈ points N.domain, z ∈ (P211.FF N).trace → pt z ∈ V.loop.trace →
    ∃ t i, CellIndex N.domain (P211.FF N) i ∧
      V.side t = onSphere (cell N.domain (P211.FF N) i)

theorem fullCells_of_carpet {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {P : S10.Wall} (hP : Occurs S P) {s : Side} {N : HalfNode}
    (hd : N.domain = sideWindow P s) (hb : Bornology.IsBounded (points N.domain))
    (hc : pt '' (P211.FF N).trace = sideCarpet S P s \ {pole}) : FullCells S N := by
  intro V hV z hz hzF hzV
  have hzP : pt z ∈ P.side s := by
    rw [hd, P209.points_sideWindow (P202.valid_of hS hP)] at hz
    exact hz
  have hdir := direct_of_carpet_point hS hP hV hzV hzP
    ((hc ▸ P211.pt_mem.mpr hzF : pt z ∈ sideCarpet S P s \ {pole}).1)
  obtain ⟨t, ht⟩ := P211.exists_inner hS (P202.valid_of hS hP) hdir
  have hb' : Bornology.IsBounded (points (sideWindow P s)) := hd ▸ hb
  obtain ⟨i, hi, he⟩ := P211.child_cell hS (P202.valid_of hS hP) hb' hc hdir ht
  refine ⟨t, i, hd.symm ▸ hi, ?_⟩
  rw [hd, ← he, P211.side_eq_onSphere (P202.valid_of hS hV)
    (P211.bounded_no_pole (P202.valid_of hS hP) hb') ht]

theorem cell_inside_of_contact {U : Window} {A : Layer} {N : HalfNode} {i : ℕ}
    (_hi : CellIndex U A i)
    (hf : frontier (points N.domain) ⊆ A.trace)
    {z : ℂ} (hz : z ∈ points N.domain)
    (hzE : z ∈ closure (points (cell U A i))) :
    points (cell U A i) ⊆ points N.domain := by
  by_contra hn
  obtain ⟨w, hw, hwN⟩ := not_subset.mp hn
  obtain ⟨v, hv, hvE⟩ := mem_closure_iff_nhds.mp hzE _ (N.domain.isOpen.mem_nhds hz)
  obtain ⟨u, hu, huF⟩ := P211.meets_frontier (P211.cell_preconn _ _ i)
    N.domain.isOpen ⟨v, hvE, hv⟩ ⟨w, hw, hwN⟩
  exact (P214.cell_subset _ _ _ hu).2 (hf huF)

theorem fullCells_under {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {R N : HalfNode} (hR : FullCells S R) (hU : P211.Under R N)
    (hsub : points N.domain ⊆ points R.domain) (hn : P211.Two N)
    (hb : Bornology.IsBounded (points R.domain)) : FullCells S N := by
  intro V hV z hz hzF hzV
  obtain ⟨t, i, hi, he⟩ := hR V hV z (hsub hz) (hU.sub hzF) hzV
  have ht := P211.trace_of_side (P202.valid_of hS hV)
    (hb.subset (P202.cell_le' _ _ _)) he
  have hzE : z ∈ closure (points (cell R.domain (P211.FF R) i)) := by
    rw [ht] at hzV
    exact frontier_subset_closure (P211.pt_mem.mp hzV)
  obtain ⟨j, hj, hej⟩ := hU.down i hi
    (cell_inside_of_contact hi (hn.F.frontier.trans hU.sub) hz hzE)
  exact ⟨t, j, hj, hej ▸ he⟩

theorem fullCells_island {J : AuxiliaryField} (C : P211.Ctx J)
    {p q : Bool} {W : S10.Wall} (hW : Occurs (walls p J) W) {H : HalfNode}
    (hH : P211.Nice H) (hf : H.field = restrictField H.domain (liftAtWall J W))
    (hb : Bornology.IsBounded (points H.domain)) (hE : P211.EW (walls q J) H.domain) :
    FullCells (walls q J) H := by
  obtain ⟨V, hV, t, he⟩ := hE
  have hVv := P202.valid_of (C.val q) hV
  have hd : sideWindow V t = H.domain := by
    apply TopologicalSpace.Opens.ext
    show points (sideWindow V t) = points H.domain
    rw [P209.points_sideWindow hVv, he]
    ext z
    exact P211.pt_mem
  have hbV : Bornology.IsBounded (points (sideWindow V t)) := hd.symm ▸ hb
  have hJ := P211.jordan_side hVv hbV
  have hn : P211.Nice (P211.sideNode J V t) := C.nice q V hV t hJ [] rfl rfl
  obtain ⟨k, hk⟩ := (P200.D6_1a_of.2.2.2.2.1 ⊤ (liftAtWall J W) (liftAtWall J V)).1
    ((C.lift p W hW).trans (C.lift q V hV).symm)
  obtain ⟨hne, hcn⟩ := P211.side_window_conn hVv (P211.bounded_no_pole hVv hbV)
    (t := t) Subset.rfl
  have hD := P202.admissible_of_dirichlet (P212.isDirichlet_of_jordan hJ)
  rw [hd] at hne hcn hD
  have ht := P211.same_layer hH hn hd hb hne hcn hD (T := liftAtWall J W)
    (z := k) hf (by show restrictField _ (liftAtWall J V) = _; rw [hk]; rfl)
  apply fullCells_of_carpet (C.val q) hV hd.symm hb
  rw [← ht]
  exact C.car q V hV t

end CriticalFK.P215
