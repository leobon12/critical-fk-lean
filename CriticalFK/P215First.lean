import CriticalFK.P215ParentCells

/-! The first shifted islands contain every eligible neighbor of the base. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem asymmetric_cell_locate {N : HalfNode} (hn : P211.Nice N) {b : Bool} {m : ℕ}
    (hm : CellIndex N.domain (P211.AL N (P211.sg b)) m) :
    ∃ j, CellIndex N.domain (P211.HL N) j ∧
      (cell N.domain (P211.AL N (P211.sg b)) m = (P211.ch N j).domain ∨
        ∃ k, CellIndex (P211.ch N j).domain (P211.FF (P211.ch N j)) k ∧
          cell N.domain (P211.AL N (P211.sg b)) m =
            cell (P211.ch N j).domain (P211.FF (P211.ch N j)) k) := by
  have hH : (P211.HL N).trace ⊆ (P211.AL N (P211.sg b)).trace :=
    P211.sub_of_hit fun n h => (hn.sel b n).mpr (Or.inl h)
  have hsub := P214.cell_subset N.domain (P211.AL N (P211.sg b)) m
  obtain ⟨j, hj, hEj⟩ := P211.conn_in_cell (V := N.domain) (A := P211.HL N)
    ⟨_, P211.cell_nonempty hm⟩ (P211.cell_preconn _ _ _)
    (fun y hy => ⟨(hsub hy).1, fun h => (hsub hy).2 (hH h)⟩)
  refine ⟨j, hj, ?_⟩
  by_cases hmean : (P211.ch N j).mean = N.mean + P211.sg b
  · have hF : (P211.FF (P211.ch N j)).trace ⊆ (P211.AL N (P211.sg b)).trace :=
      P211.sub_of_hit fun n h => (hn.sel b n).mpr (Or.inr ⟨j, hj, hmean, h⟩)
    obtain ⟨k, hk, hEk⟩ := P211.conn_in_cell (V := (P211.ch N j).domain)
      (A := P211.FF (P211.ch N j)) ⟨_, P211.cell_nonempty hm⟩ (P211.cell_preconn _ _ _)
      (fun y hy => ⟨hEj hy, fun h => (hsub hy).2 (hF h)⟩)
    obtain ⟨l, hl, he⟩ := P211.sel_high hn.sel (fun i hi => (hn.kids i hi).1) hj hmean hk
    have hml : m = l := P202.cell_unique (P211.cell_nonempty hm) (he ▸ hEk (P211.cell_nonempty hm))
    exact Or.inr ⟨k, hk, by rw [he, hml]⟩
  · obtain ⟨l, hl, he⟩ := P211.sel_low hn.sel (fun i hi => (hn.kids i hi).1) hn.two hj hmean
    have hml : m = l := P202.cell_unique (P211.cell_nonempty hm) (he ▸ hEj (P211.cell_nonempty hm))
    exact Or.inl (by rw [he, hml])

theorem first_shifted_neighbor {J : AuxiliaryField} (C : P211.Ctx J)
    {W : S10.Wall} (hW : Occurs (walls false J) W) {s : Side}
    (hs : IsJordanWindow (sideWindow W s)) {P : S10.Wall} {r : Side}
    (hP : EnclosingParent (walls true J) (W.side s) P r)
    (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
    (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
      pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
    {V : S10.Wall} (hV : Occurs (walls true J) V)
    (hin : (V.loop.trace ∩ W.side s).Nonempty)
    (htouch : (V.loop.trace ∩ W.loop.trace).Nonempty) :
    V.loop.trace ⊆ pt '' (P211.HL (P211.sideNode J W s)).trace := by
  have hWv := P202.valid_of (C.val false) hW
  have hPv := P202.valid_of (C.val true) hP.1
  have hVv := P202.valid_of (C.val true) hV
  have henc := (P209.enc_iff (C.val true) hWv hP.1).mp hP
  obtain ⟨y, hyV, hyW⟩ := hin
  have hne : V.loop ≠ P.loop := fun he =>
    disjoint_left.mp (P209.enc_loop (C.val true) hWv hP.1 henc) (he ▸ hyV) hyW
  have hVP : V.loop.trace ⊆ P.side r := P202.sub_side hPv
    (P202.trace_connected hVv).isPreconnected (P202.disj_of (C.val true) hV hP.1 hne)
    ⟨y, hyV, P209.enc_sub (C.val true) hWv hP.1 henc hyW⟩
  obtain ⟨x, hxV, hxW⟩ := htouch
  have hxC : x ∈ sideCarpet (walls true J) P r := by
    rw [P209.sideCarpet_eq (C.val true) hP.1]
    exact ⟨subset_closure (hVP hxV),
      disjoint_left.mp (P209.enc_trace (C.val true) hWv hP.1 henc hNC) hxW⟩
  have hdir := direct_of_carpet_point (C.val true) hP.1 hV hxV (hVP hxV) hxC
  obtain ⟨t, m, hm, he⟩ := parent_child_asymmetric (C.val true) hWv hs.2 hP hNC hA hdir hyV hyW
  let N := P211.sideNode J W s
  have hn : P211.Nice N := C.nice false W hW s hs [] rfl rfl
  change V.side t = onSphere (cell N.domain (P211.AL N (P211.sg b)) m) at he
  obtain ⟨j, hj, hlow | ⟨k, hk, hhigh⟩⟩ := asymmetric_cell_locate hn hm
  · rw [hlow] at he
    rw [P211.trace_of_side hVv (hs.2.subset (P202.cell_le' _ _ _)) he]
    exact image_mono (P211.frontier_cell hn.two.A.frontier j)
  · have hlive := P211.live_one (c := baseMean W s) (N := N) rfl rfl rfl hn.two hj
    have hchild : P211.Nice (P211.ch N j) := P211.nice_ch
      (C.nice false W hW s hs [j] hlive.1 hlive.2)
    rw [hhigh] at he
    have ht := P211.trace_of_side hVv
      (hs.2.subset ((P202.cell_le' _ _ _).trans (P202.cell_le' _ _ _))) he
    rw [ht] at hxV
    obtain ⟨z, hz, rfl⟩ := hxV
    have hzN := P202.cell_le' N.domain (P211.HL N) j
      (hchild.rim k hk (frontier_subset_closure hz))
    have hzW : pt z ∈ W.side s := by
      change z ∈ points (sideWindow W s) at hzN
      rwa [P209.points_sideWindow hWv] at hzN
    exact False.elim (disjoint_left.mp (P202.side_disj hWv s) hzW hxW)

end CriticalFK.P215
