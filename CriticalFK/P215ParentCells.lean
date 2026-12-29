import CriticalFK.P215FullCells
import CriticalFK.P209Enc

/-! Recognition of the shifted cells in the initial penetrating half-cells. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem parent_child_asymmetric {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    {W P V : S10.Wall} (hW : W.Valid) {s r : Side}
    (hb : Bornology.IsBounded (points (sideWindow W s)))
    (hP : EnclosingParent S (W.side s) P r)
    (hNC : ∀ V, Occurs S V → NoCrossing W V) {A : Layer}
    (hA : (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole} = pt '' A.trace)
    (hV : DirectChild S P r V) {x : Sph} (hxV : x ∈ V.loop.trace) (hxW : x ∈ W.side s) :
    ∃ t i, CellIndex (sideWindow W s) A i ∧
      V.side t = onSphere (cell (sideWindow W s) A i) := by
  have hPv := P202.valid_of hS hP.1
  have hVv := P202.valid_of hS hV.1
  obtain ⟨t, ht⟩ := P211.exists_inner hS hPv hV
  have hne : V.loop ≠ P.loop := by
    intro he
    exact disjoint_left.mp (P202.side_disj hPv r) (hV.2.1 hxV) (he ▸ hxV)
  have hin : V.side t ⊆ W.side s := by
    rcases P209.enc_hole hS hW hP.1 ((P209.enc_iff hS hW hP.1).mp hP)
      hNC ⟨hV.1, hne, ht⟩ with h | h
    · exact h
    · exact False.elim (disjoint_left.mp
        ((P209.sides hW s).disj.closure_right (P209.sides hW s).openA) hxW
        (closure_mono h ((P209.sides hVv t).clA hxV)))
  have hp := P211.bounded_no_pole hW hb
  have he := P211.side_eq_onSphere hVv hp hin
  obtain ⟨hne, hcn⟩ := P211.side_window_conn hVv hp hin
  have hsub : points (sideWindow V t) ⊆ points (sideWindow W s) := by
    rw [P209.points_sideWindow hVv, P209.points_sideWindow hW]
    exact preimage_mono hin
  obtain ⟨i, hi, hiE⟩ := P211.is_cell (A := A) hne hcn hsub
    (show Disjoint (points (sideWindow V t)) A.trace from by
      refine disjoint_left.mpr fun z hz hzA => ?_
      have hzV : pt z ∈ V.side t := he ▸ P211.pt_mem.mpr hz
      have hh := (hA.symm ▸ P211.pt_mem.mpr hzA :
        pt z ∈ (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole})
      rcases hh.1.2 with hh | hh
      · exact hh.2 (mem_iUnion.mpr ⟨V, mem_iUnion.mpr ⟨hV,
          mem_iUnion.mpr ⟨t, mem_iUnion.mpr ⟨ht, hzV⟩⟩⟩⟩)
      · exact disjoint_left.mp (P202.side_disj hW s) (hin hzV) hh)
    (show frontier (points (sideWindow V t)) ⊆ A.trace from by
      intro z hz
      have hzV := P212.frontier_pt hz
      rw [he, (P209.sides hVv t).frontierA] at hzV
      apply P211.pt_mem.mp
      rw [← hA]
      exact ⟨⟨closure_mono hin ((P209.sides hVv t).clA hzV),
        Or.inl (P202.trace_sub_sideCarpet hS hV hzV)⟩, OnePoint.coe_ne_infty z⟩)
  exact ⟨t, i, hi, by rw [← hiE, he]⟩

theorem fullCells_first_high {J : AuxiliaryField} (C : P211.Ctx J)
    {W : S10.Wall} (hW : Occurs (walls false J) W) {s : Side}
    (hs : IsJordanWindow (sideWindow W s)) {P : S10.Wall} {r : Side}
    (hP : EnclosingParent (walls true J) (W.side s) P r)
    (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
    {i : ℕ} (hi : CellIndex (sideWindow W s) (P211.HL (P211.sideNode J W s)) i)
    (hm : (P211.ch (P211.sideNode J W s) i).mean = baseMean W s + P211.sg b) :
    FullCells (walls true J) (P211.ch (P211.sideNode J W s) i) := by
  let N := P211.sideNode J W s
  have hn : P211.Nice N := C.nice false W hW s hs [] rfl rfl
  have hWv := P202.valid_of (C.val false) hW
  have hF : (P211.FF (P211.ch N i)).trace ⊆ (P211.AL N (P211.sg b)).trace :=
    P211.sub_of_hit fun n h => (hn.sel b n).mpr (Or.inr ⟨i, hi, hm, h⟩)
  have hH : (P211.HL N).trace ⊆ (P211.AL N (P211.sg b)).trace :=
    P211.sub_of_hit fun n h => (hn.sel b n).mpr (Or.inl h)
  intro V hV z hz hzF hzV
  have hzW : pt z ∈ W.side s := by
    have hz' := P202.cell_le' N.domain (P211.HL N) i hz
    change z ∈ points (sideWindow W s) at hz'
    rwa [P209.points_sideWindow hWv] at hz'
  have hzA := (hA.symm ▸ P211.pt_mem.mpr (hF hzF) :
    pt z ∈ (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole})
  have hzC := hzA.1.2.resolve_right
    (disjoint_left.mp (P202.side_disj hWv s) hzW)
  have hdir := direct_of_carpet_point (C.val true) hP.1 hV hzV
    (P209.enc_sub (C.val true) hWv hP.1 ((P209.enc_iff (C.val true) hWv hP.1).mp hP) hzW) hzC
  obtain ⟨t, k, hk, he⟩ := parent_child_asymmetric (C.val true) hWv hs.2 hP hNC hA hdir hzV hzW
  have hbE := hs.2.subset (P202.cell_le' N.domain (P211.AL N (P211.sg b)) k)
  have ht := P211.trace_of_side (P202.valid_of (C.val true) hV) hbE he
  have hzE : z ∈ closure (points (cell N.domain (P211.AL N (P211.sg b)) k)) := by
    rw [ht] at hzV
    exact frontier_subset_closure (P211.pt_mem.mp hzV)
  have hEN := cell_inside_of_contact hk
    ((P211.frontier_cell hn.two.A.frontier i).trans hH) hz hzE
  obtain ⟨l, hl, hEl⟩ := P211.conn_in_cell (V := (P211.ch N i).domain)
    (A := P211.FF (P211.ch N i)) ⟨_, P211.cell_nonempty hk⟩ (P211.cell_preconn _ _ _)
    (fun y hy => ⟨hEN hy, fun h => (P214.cell_subset _ _ _ hy).2 (hF h)⟩)
  obtain ⟨m, hm', hem⟩ := P211.sel_high hn.sel (fun j hj => (hn.kids j hj).1) hi hm hl
  have hkm : k = m := P202.cell_unique (P211.cell_nonempty hk)
    (hem ▸ hEl (P211.cell_nonempty hk))
  refine ⟨t, l, hl, ?_⟩
  rw [hem, ← hkm]
  exact he

end CriticalFK.P215
