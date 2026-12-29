import CriticalFK.P738States
import CriticalFK.P738Cover

/-! The two sides of an ordinary wall: the state of the root, the first
shifted cells, and the walls which touch the base. -/
set_option autoImplicit false
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P738
open S10 S11 P221

section
variable {J : AuxiliaryField} (D : Sample J) {W : S10.Wall}
  (hW : Occurs (walls false J) W) {s : Side} {P : S10.Wall} {r : Side}
  (hP : EnclosingParent (walls true J) (W.side s) P r)
  (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V) {b : Bool}
  (hA : (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole} =
    pt '' (P211.AL (P211.sideNode J W s) (P211.sg b)).trace)
include D hW

theorem root_ne : (points (sideWindow W s)).Nonempty :=
  (connected_of_dirichlet (P220.sideWindow_dirichlet (P202.valid_of (D.ctx.val false) hW)
    (D.pole false W hW) s)).nonempty

theorem root_nice : PNice (P211.sideNode J W s) := D.nice false W hW s [] (root_ne D hW)

theorem root_kids {i : ℕ} (hi : CellIndex (sideWindow W s) (P211.HL (P211.sideNode J W s)) i) :
    PNice (P211.ch (P211.sideNode J W s) i) :=
  pnice_ch (D.nice false W hW s [i] ⟨_, P211.cell_nonempty hi⟩)

include hP hNC hA

theorem root_state : State J (P211.sideNode J W s) (P211.sg b) := by
  have hWv := P202.valid_of (D.ctx.val false) hW
  have hN := root_nice D hW (s := s)
  have hcar := D.ctx.car false W hW s
  have hk : ∀ j, CellIndex (P211.sideNode J W s).domain (P211.HL (P211.sideNode J W s)) j →
      PlaneTwo (P211.ch (P211.sideNode J W s) j) := fun j hj => (root_kids D hW hj).two
  have hsg : P211.sg b ≠ 0 := by cases b <;> norm_num [P211.sg]
  refine ⟨P211.sg_cases b, fun i hi => ⟨fun hm => ?_, fun hm n hn => ?_⟩,
    fun i hi => cell_planarWallSide (D.ctx.val false) (D.pole false) hWv hcar hi,
    planarFullCells_of_carpet (D.ctx.val false) (D.pole false) hW rfl hcar⟩
  · obtain ⟨n, hn, e⟩ := plane_sel_low hN.sel hk hN.two hi (b := b) fun h => hsg (by linarith)
    rw [e]
    exact parent_cell_plane (D.ctx.val true) (D.pole true) hWv hP hNC hA hn
  · obtain ⟨m, hm1, e⟩ := plane_sel_high hN.sel hk hi hm hn
    rw [e]
    exact parent_cell_plane (D.ctx.val true) (D.pole true) hWv hP hNC hA hm1

/-- An interior contact with the asymmetric layer is a contact with a direct child. -/
theorem contact_cell {V : S10.Wall} (hV : Occurs (walls true J) V) {z : ℂ}
    (hzW : pt z ∈ W.side s) (hzV : pt z ∈ V.loop.trace)
    (hzA : z ∈ (P211.AL (P211.sideNode J W s) (P211.sg b)).trace) :
    ∃ t k, CellIndex (sideWindow W s) (P211.AL (P211.sideNode J W s) (P211.sg b)) k ∧
      sideWindow V t = cell (sideWindow W s) (P211.AL (P211.sideNode J W s) (P211.sg b)) k := by
  have hWv := P202.valid_of (D.ctx.val false) hW
  have hzA' := (hA.symm ▸ P211.pt_mem.mpr hzA :
    pt z ∈ (closure (W.side s) ∩ (sideCarpet (walls true J) P r ∪ W.loop.trace)) \ {pole})
  have hzC := hzA'.1.2.resolve_right (disjoint_left.mp (P202.side_disj hWv s) hzW)
  have hdir := P215.direct_of_carpet_point (D.ctx.val true) hP.1 hV hzV
    (P209.enc_sub (D.ctx.val true) hWv hP.1
      ((P209.enc_iff (D.ctx.val true) hWv hP.1).mp hP) hzW) hzC
  exact parent_child_plane (D.ctx.val true) (D.pole true) hWv hP hNC hA hdir hzV hzW

/-- Full cells of the first half-cells. -/
theorem first_full {i : ℕ}
    (hi : CellIndex (sideWindow W s) (P211.HL (P211.sideNode J W s)) i) :
    PlanarFullCells (walls true J) (P211.ch (P211.sideNode J W s) i) := by
  let N := P211.sideNode J W s
  have hWv := P202.valid_of (D.ctx.val false) hW
  have hN : PNice N := root_nice D hW
  have hst := root_state D hW hP hNC hA
  have hk : ∀ j, CellIndex N.domain (P211.HL N) j → PlaneTwo (P211.ch N j) :=
    fun j hj => (root_kids D hW hj).two
  by_cases hm : (P211.ch N i).mean = N.mean + P211.sg b
  · have hF : (P211.FF (P211.ch N i)).trace ⊆ (P211.AL N (P211.sg b)).trace :=
      P211.sub_of_hit fun n h => (hN.sel b n).mpr (Or.inr ⟨i, hi, hm, h⟩)
    have hH : (P211.HL N).trace ⊆ (P211.AL N (P211.sg b)).trace :=
      P211.sub_of_hit fun n h => (hN.sel b n).mpr (Or.inl h)
    intro V hV z hz hzF hzV
    have hzW : pt z ∈ W.side s := by
      have hz' := P202.cell_le' N.domain (P211.HL N) i hz
      change z ∈ points (sideWindow W s) at hz'
      rwa [P209.points_sideWindow hWv] at hz'
    obtain ⟨t, k, hk', he⟩ := contact_cell D hW hP hNC hA hV hzW hzV (hF hzF)
    have hzE := mem_closure_side (P202.valid_of (D.ctx.val true) hV) he hzV
    have hEN := P215.cell_inside_of_contact hk'
      ((P211.frontier_cell hN.two.A.frontier i).trans hH) hz hzE
    obtain ⟨l, hl, hEl⟩ := P211.conn_in_cell (V := (P211.ch N i).domain)
      (A := P211.FF (P211.ch N i)) ⟨_, P211.cell_nonempty hk'⟩ (P211.cell_preconn _ _ _)
      (fun y hy => ⟨hEN hy, fun h => (P214.cell_subset _ _ _ hy).2 (hF h)⟩)
    obtain ⟨m, _, hem⟩ := plane_sel_high hN.sel hk hi hm hl
    have hkm : k = m := P202.cell_unique (P211.cell_nonempty hk')
      (hem ▸ hEl (P211.cell_nonempty hk'))
    exact ⟨t, l, hl, by rw [hem, ← hkm]; exact he.symm⟩
  · have hlow : (P211.ch N i).mean = N.mean - P211.sg b := by
      rcases P211.sg_cases b with h | h <;> rcases plane_ch_mean hN.two hi with h' | h' <;>
        rw [h] at hm ⊢ <;> first | linarith | (exfalso; apply hm; linarith)
    exact (island D hW (root_kids D hW hi) (P212.next_field 0 _ i (V := ⊤) _ le_top rfl)
      ((hst.other i hi).1 hlow)).2

/-- Every wall which enters the side and touches the base is drawn at once. -/
theorem first_neighbor {V : S10.Wall} (hV : Occurs (walls true J) V)
    (hin : (V.loop.trace ∩ W.side s).Nonempty)
    (htouch : (V.loop.trace ∩ W.loop.trace).Nonempty) :
    V.loop.trace ⊆ pt '' (P211.HL (P211.sideNode J W s)).trace := by
  have hWv := P202.valid_of (D.ctx.val false) hW
  have hPv := P202.valid_of (D.ctx.val true) hP.1
  have hVv := P202.valid_of (D.ctx.val true) hV
  have henc := (P209.enc_iff (D.ctx.val true) hWv hP.1).mp hP
  obtain ⟨y, hyV, hyW⟩ := hin
  have hne : V.loop ≠ P.loop := fun he =>
    disjoint_left.mp (P209.enc_loop (D.ctx.val true) hWv hP.1 henc) (he ▸ hyV) hyW
  have hVP : V.loop.trace ⊆ P.side r := P202.sub_side hPv
    (P202.trace_connected hVv).isPreconnected (P202.disj_of (D.ctx.val true) hV hP.1 hne)
    ⟨y, hyV, P209.enc_sub (D.ctx.val true) hWv hP.1 henc hyW⟩
  obtain ⟨x, hxV, hxW⟩ := htouch
  have hxC : x ∈ sideCarpet (walls true J) P r := by
    rw [P209.sideCarpet_eq (D.ctx.val true) hP.1]
    exact ⟨subset_closure (hVP hxV),
      disjoint_left.mp (P209.enc_trace (D.ctx.val true) hWv hP.1 henc hNC) hxW⟩
  have hdir := P215.direct_of_carpet_point (D.ctx.val true) hP.1 hV hxV (hVP hxV) hxC
  obtain ⟨t, m, hm, he⟩ := parent_child_plane (D.ctx.val true) (D.pole true) hWv hP hNC hA
    hdir hyV hyW
  let N := P211.sideNode J W s
  have hN : PNice N := root_nice D hW
  change CellIndex N.domain (P211.AL N (P211.sg b)) m at hm
  change sideWindow V t = cell N.domain (P211.AL N (P211.sg b)) m at he
  have htr := side_trace_eq_planar_frontier hVv (D.pole true V hV) t
  have hk : ∀ j, CellIndex N.domain (P211.HL N) j → PlaneTwo (P211.ch N j) :=
    fun j hj => (root_kids D hW hj).two
  have hH : (P211.HL N).trace ⊆ (P211.AL N (P211.sg b)).trace :=
    P211.sub_of_hit fun n h => (hN.sel b n).mpr (Or.inl h)
  have hsub := P214.cell_subset N.domain (P211.AL N (P211.sg b)) m
  obtain ⟨j, hj, hEj⟩ := P211.conn_in_cell (V := N.domain) (A := P211.HL N)
    ⟨_, P211.cell_nonempty hm⟩ (P211.cell_preconn _ _ _)
    (fun y hy => ⟨(hsub hy).1, fun h => (hsub hy).2 (hH h)⟩)
  by_cases hmean : (P211.ch N j).mean = N.mean + P211.sg b
  · exfalso
    have hF : (P211.FF (P211.ch N j)).trace ⊆ (P211.AL N (P211.sg b)).trace :=
      P211.sub_of_hit fun n h => (hN.sel b n).mpr (Or.inr ⟨j, hj, hmean, h⟩)
    obtain ⟨k, hk', hEk⟩ := P211.conn_in_cell (V := (P211.ch N j).domain)
      (A := P211.FF (P211.ch N j)) ⟨_, P211.cell_nonempty hm⟩ (P211.cell_preconn _ _ _)
      (fun y hy => ⟨hEj hy, fun h => (hsub hy).2 (hF h)⟩)
    rw [htr] at hxV
    obtain ⟨z, hz, rfl⟩ := hxV
    rw [he] at hz
    have hzN := P202.cell_le' N.domain (P211.HL N) j ((root_kids D hW hj).rim k hk'
      (closure_mono hEk (frontier_subset_closure hz)))
    have hzW : pt z ∈ W.side s := by
      change z ∈ points (sideWindow W s) at hzN
      rwa [P209.points_sideWindow hWv] at hzN
    exact disjoint_left.mp (P202.side_disj hWv s) hzW hxW
  · obtain ⟨l, _, hel⟩ := plane_sel_low hN.sel hk hN.two hj hmean
    have hml : m = l := P202.cell_unique (P211.cell_nonempty hm)
      (hel ▸ hEj (P211.cell_nonempty hm))
    rw [htr, he, hml, ← hel]
    exact image_mono (P211.frontier_cell hN.two.A.frontier j)
end

end CriticalFK.P738
