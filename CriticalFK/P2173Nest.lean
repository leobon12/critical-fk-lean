import CriticalFK.P1629Leaf
import CriticalFK.P1646
import CriticalFK.P1648Source
import CriticalFK.P1374Touch
import CriticalFK.P1799Node

/-! P2173, part 1 (one finite map): a sweep or a terminal which uses an inner slot of a slice lies in the disk behind the ring of the slice (`below_of_use`). No limit, no law, no names of children. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2173
open I01 S03 ST1 P872 P873 P865
open P1685 (Opens slice_mem chunk_data piece_read sweep_data jump_data)
open P1629 (Uses rim_iff slice_opens)

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

theorem state_cell {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {z} (hz : mosaicState x n l = some z) : z.disk.cell ⊆ c.disk.cell := by
  induction l generalizing z with
  | zero => rw [P874.requestState_zero hc] at hz; cases hz; exact subset_rfl
  | succ l ih =>
    have hl := P1374.state_length (by rw [hz]; rfl)
    obtain ⟨z',h1,h2,h3,-,h5⟩ := step_data hc (List.getElem?_eq_getElem (show l < (mosaicTrace x n).length by omega))
    cases hz.symm.trans h5
    exact (P1374.event_cells h3 h2).2.trans (ih h1)

/-- The child of a step lies in the caller. -/
theorem child_cell {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l : ℕ} {e} (he : (mosaicTrace x n)[l]? = some e) : e.child.cell ⊆ c.disk.cell := by
  obtain ⟨z,h1,h2,h3,-,-⟩ := step_data hc he
  exact (P1374.event_cells h3 h2).1.trans (state_cell hc h1)

theorem under_cell {n a : S12.Address} (h : Under n a) {d} (hd : mosaicCaller x a = some d) :
    ∃ c, mosaicCaller x n = some c ∧ nameDarts x a ⊆ nameDarts x n ∧ d.disk.cell ⊆ c.disk.cell := by
  induction h generalizing d with
  | refl => exact ⟨d,hd,subset_rfl,subset_rfl⟩
  | @tail u v _ hv ih =>
    obtain ⟨s,rfl⟩ := hv
    obtain ⟨c0,l,e,h0,he,hde⟩ := P1629.child_step hd
    obtain ⟨c,h1,h2,h3⟩ := ih h0
    obtain ⟨l',e',he',hde',hn,ha⟩ := child_darts hd
    refine ⟨c,h1,?_,?_⟩
    · rw [hn]; exact (ha.trans ((at_sub l').trans (st_sub h0 l'))).trans h2
    · rw [hde, P505.detachedCaller_disk]; exact (child_cell h0 he).trans h3

/-- Two callers below one caller: they are the same, or one lies in a disk which a step of the other cuts off, or they are apart. -/
theorem tri {u n : S12.Address} (hn : Under u n) : ∀ {u' b : S12.Address}, mosaicCaller x u = mosaicCaller x u' → Under u' b → ∀ {c c'}, mosaicCaller x n = some c → mosaicCaller x b = some c' →
    mosaicCaller x n = mosaicCaller x b ∨
      (∃ (l : ℕ) (e : PeelEvent (representative x.2.1.1.1)), (mosaicTrace x n)[l]? = some e ∧ nameDarts x b ⊆ range e.child.dart ∧ c'.disk.cell ⊆ e.child.cell) ∨
      (∃ (l : ℕ) (e : PeelEvent (representative x.2.1.1.1)), (mosaicTrace x b)[l]? = some e ∧ nameDarts x n ⊆ range e.child.dart) ∨ Disjoint (nameDarts x n) (nameDarts x b) := by
  induction hn using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro u' b h hb c c' hc hc'
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨w,⟨s,rfl⟩,hb'⟩
    · exact .inl h
    · obtain ⟨d,hd,h1,h2⟩ := under_cell hb' hc'
      obtain ⟨c0,l,e,h0,he,hde⟩ := P1629.child_step hd
      have htr : mosaicTrace x n = mosaicTrace x u' := by simp [mosaicTrace, h]
      refine .inr (.inl ⟨l,e,by rw [htr]; exact he,?_,?_⟩)
      · rw [nameDarts_eq hd, hde, P505.detachedCaller_disk] at h1; exact h1
      · rw [hde, P505.detachedCaller_disk] at h2; exact h2
  | @head u w hw hn ih =>
    obtain ⟨s,rfl⟩ := hw
    intro u' b h hb c c' hc hc'
    obtain ⟨d,hd,hsub⟩ := under_some hn hc
    obtain ⟨c0,l,e,h0,he,hde⟩ := P1629.child_step hd
    have htr : mosaicTrace x u = mosaicTrace x u' := by simp [mosaicTrace, h]
    have hnd : nameDarts x (child u s) = range e.child.dart := by rw [nameDarts_eq hd, hde, P505.detachedCaller_disk]
    rcases Relation.ReflTransGen.cases_head hb with rfl | ⟨w,⟨s',rfl⟩,hb'⟩
    · exact .inr (.inr (.inl ⟨l,e,by rw [← htr]; exact he,hsub.trans hnd.le⟩))
    · obtain ⟨d',hd',hsub'⟩ := under_some hb' hc'
      obtain ⟨c1,l',e',h1,he',hde'⟩ := P1629.child_step hd'
      obtain rfl := Option.some.inj ((h0.symm.trans h).trans h1)
      rw [← htr] at he'
      by_cases hl : l = l'
      · subst hl
        obtain rfl := Option.some.inj (he.symm.trans he')
        exact ih (by rw [hd, hd', hde, hde']) hb' hc hc'
      · have hnd' : nameDarts x (child u' s') = range e'.child.dart := by rw [nameDarts_eq hd', hde', P505.detachedCaller_disk]
        refine .inr (.inr (.inr ((at_disj h0 hl).mono (hsub.trans ?_) (hsub'.trans ?_))))
        · rw [hnd]; exact child_at h0 he
        · rw [hnd']; exact child_at h0 he'

/-- **A state with a slot of the child on its rim, but without the triangle which opens the slot, belongs to a caller behind the ring.** -/
theorem behind_ring {a b : S12.Address} {c c'} (hc : mosaicCaller x a = some c) (hc' : mosaicCaller x b = some c') {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e)
    {d : TutteSide (representative x.2.1.1.1)} (hd : d ∈ range e.child.dart) {u : Flag (ST4.size x.1)} (hu : (.inl u : TutteSide (representative x.2.1.1.1)) ∈ At x a l)
    {l' : ℕ} {z} (hz : mosaicState x b l' = some z) (hdz : d ∈ range z.disk.dart) (huz : (.inl u : TutteSide (representative x.2.1.1.1)) ∉ range z.disk.dart) : c'.disk.cell ⊆ e.child.cell := by
  have hda : d ∈ At x a l := child_at hc he hd
  have hdb : d ∈ nameDarts x b := st_sub hc' l' ⟨z,hz,hdz⟩
  have hda' : d ∈ nameDarts x a := st_sub hc l (at_sub l hda)
  have key : ∀ ρ, Under ρ a → Under ρ b → c'.disk.cell ⊆ e.child.cell := by
    intro ρ g1 g2
    rcases tri g1 rfl g2 hc hc' with g | ⟨l1,e1,he1,g,g'⟩ | ⟨l1,e1,he1,g⟩ | g
    · exfalso
      have hz' : mosaicState x a l' = some z := by rw [← hz]; simp only [mosaicState, g]
      rcases le_or_gt l' l with hl | hl
      · obtain ⟨y,hy,hu'⟩ := at_sub l hu
        exact huz ((state_anti hc hl hz' hy).2 hu')
      · exact disjoint_left.1 (at_st hc hl) hda ⟨z,hz',hdz⟩
    · have : l1 = l := by
        by_contra hl
        exact disjoint_left.1 (at_disj hc hl) (child_at hc he1 (g hdb)) hda
      subst this
      cases he.symm.trans he1
      exact g'
    · exfalso
      have h1 := child_at hc' he1 (g hda')
      have hl : l' ≤ l1 := by
        by_contra hl
        exact disjoint_left.1 (at_st hc' (not_le.1 hl)) h1 ⟨z,hz,hdz⟩
      obtain ⟨y,hy,hu'⟩ := at_sub l1 (child_at hc' he1 (g (st_sub hc l (at_sub l hu))))
      exact huz ((state_anti hc' hl hz hy).2 hu')
    · exact (disjoint_left.1 g hda' hdb).elim
  obtain ⟨pair,hp⟩ := cut_of hc
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  rcases under_root a with h1 | h1 <;> rcases under_root b with h2 | h2
  · exact key _ h1 h2
  · exact (disjoint_left.1 hroot ((under_some h1 hc).choose_spec.2 hda') ((under_some h2 hc').choose_spec.2 hdb)).elim
  · exact (disjoint_left.1 hroot ((under_some h2 hc').choose_spec.2 hdb) ((under_some h1 hc).choose_spec.2 hda')).elim
  · exact key _ h1 h2

theorem arc_mem {B : List ℕ} {f : ℕ → ℕ} {u v w : ℕ} (hf : ∀ r < v, u ≤ r → f r < B.length) (h : w ∈ P965.arc B f u v) : w ∈ B := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 h
  have hr := List.mem_range'_1.1 hr
  have h1 := hf r (by omega) hr.1
  rw [List.getElem?_eq_getElem h1]
  exact List.getElem_mem h1

theorem iface_mem {n : ℕ+} {M : Decorated n} {r : RingPanel M} {lo hi : ℕ} {o : Bool} {v : ℕ} :
    v ∈ (r.interface lo hi o).map Prod.fst ↔ ∃ k, lo ≤ r.baseIndex k ∧ r.baseIndex k < hi ∧ r.outerBase k = o ∧ r.label k = some v := by
  unfold RingPanel.interface
  rw [List.zipIdx_map_fst, List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,hv⟩
    have h := of_decide_eq_true (List.mem_filter.1 hk).2
    exact ⟨k,h.1,h.2.1,h.2.2,hv⟩
  · rintro ⟨k,h1,h2,h3,hv⟩
    exact ⟨k,List.mem_filter.2 ⟨List.mem_finRange k,decide_eq_true ⟨h1,h2,h3⟩⟩,hv⟩

theorem iface_all {n : ℕ+} {M : Decorated n} {r : RingPanel M} {lo hi O : ℕ} {o : Bool} {v : ℕ} (hO : ∀ k, r.baseIndex k < O)
    (h : v ∈ (r.interface lo hi o).map Prod.fst) : v ∈ (r.interface 0 O o).map Prod.fst := by
  obtain ⟨k,-,-,h3,h4⟩ := iface_mem.1 h
  exact iface_mem.2 ⟨k,Nat.zero_le _,hO k,h3,h4⟩

/-- The disk behind the ring of a slice. -/
def Inside (p : MosaicPiece x) : Set (FlagSphere (representative x.2.1.1.1).1.val) :=
  match p.request with
  | .central _ _ => ((mosaicCaller x [0]).map (·.disk.cell)).getD ∅
  | _ => ((p.events.head?).map (·.child.cell)).getD ∅

/-- What a sweep or a terminal uses stands on the rim of one of its states. -/
theorem use_state (H : finiteMosaicAdmissible x P h m) {k : ℕ} {q : MosaicPiece x} (hq : (finiteMosaicPieces x P h m)[k]? = some q) (hc : q.request.isChunk = false) {v : ℕ} (hU : Uses q v) :
    ∃ b c l z, mosaicCaller x b = some c ∧ mosaicState x b l = some z ∧ Exact z.disk ∧ Function.Injective z.disk.dart ∧ v ∈ z.disk.boundary ∧ q.cell ⊆ c.disk.cell := by
  have hv := H.2.1 q (List.mem_of_getElem? hq)
  obtain ⟨hr,hread⟩ := piece_read hq
  rcases hU with ⟨h1,-⟩ | ⟨h1,z,w,h2,h3,h4⟩ | ⟨a,t,z,h1,h2,h3⟩
  · rw [hc] at h1; cases h1
  · obtain ⟨a,c,l,r,z',w',g1,g2,g3,g4,g5,g6,g7,⟨t,u,g8⟩,-⟩ := sweep_data hq hv h1
    cases h2.symm.trans g6
    cases h3.symm.trans g7
    have hcell : q.cell ⊆ c.disk.cell := by
      unfold MosaicPiece.cell
      rw [g8]
      rw [g8] at hread
      refine iUnion_subset fun i => ?_
      have hev : q.events = ((mosaicTrace x a).drop q.first).take (q.last - q.first) := by rw [hread]; rfl
      have hb : q.before = mosaicState x a q.first := by rw [hread]; rfl
      have hi : i.val < q.last - q.first := by
        have := i.isLt; have h5 := congrArg List.length hev; rw [List.length_take] at h5; omega
      have he : (mosaicTrace x a)[q.first + i]? = some q.events[i] := by
        have h5 : q.events[i.val]? = some q.events[i] := List.getElem?_eq_getElem i.isLt
        have h6 := (congrArg (fun l => l[i.val]?) hev).symm.trans h5
        rwa [List.getElem?_take_of_lt hi, List.getElem?_drop] at h6
      obtain ⟨y,y1,y2,y3,-,-⟩ := step_data g1 he
      have hbe : q.eventBefore i = some y := by
        unfold MosaicPiece.eventBefore
        split_ifs with h0
        · rw [hb, ← y1, h0, Nat.add_zero]
        · have h5 : q.events[i.val - 1]? = (mosaicTrace x a)[q.first + (i.val - 1)]? := by
            refine (congrArg (fun l => l[i.val - 1]?) hev).trans ?_
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          have hlt := (List.getElem?_eq_some_iff.1 he).1
          obtain ⟨y',-,-,-,-,y6⟩ := step_data g1 (List.getElem?_eq_getElem (show q.first + (i.val - 1) < (mosaicTrace x a).length by omega))
          rw [show q.first + (i.val - 1) + 1 = q.first + i.val by omega, y1] at y6
          rw [h5, List.getElem?_eq_getElem (show q.first + (i.val - 1) < (mosaicTrace x a).length by omega), Option.map_some, y6]
      rw [hbe]
      exact union_subset (child_cell g1 he) ((P1374.exposed_sub y3 y2).trans (state_cell g1 y1))
    by_cases hvz : v ∈ z.disk.boundary
    · exact ⟨a,c,l,z,g1,g4,(state_anti g1 le_rfl g4 g4).1,(P1649.valid_state g1 g3 g4).1,hvz,hcell⟩
    · refine ⟨a,c,r,w,g1,g5,(state_anti g1 le_rfl g5 g5).1,(P1649.valid_state g1 g3 g5).1,?_,hcell⟩
      by_contra h
      exact h4 (iff_of_false hvz h)
  · rw [h1] at hread
    have hz : mosaicState x a q.first = some z := by rw [← h2, hread]; rfl
    obtain ⟨c,hc'⟩ := P1312.caller_of_state (x := x) (n := a) (l := q.first) (by rw [hz]; rfl)
    refine ⟨a,c,_,z,hc',hz,(state_anti hc' le_rfl hz hz).1,?_,h3,?_⟩
    · rcases Nat.eq_zero_or_pos (mosaicTrace x a).length with h0 | h0
      · have hl := P1374.state_length (by rw [hz]; rfl)
        rw [show q.first = 0 by omega, P874.requestState_zero hc'] at hz
        cases hz
        exact (P1649.caller_valid c hc').1
      · exact (P1649.valid_state hc' h0 hz).1
    · unfold MosaicPiece.cell
      rw [h1, h2]
      exact state_cell hc' hz

/-- **A piece which uses an inner slot of a slice lies behind the ring**, if it is no slice. -/
theorem below_of_use (H : finiteMosaicAdmissible x P h m) {i : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hq : p.request.isChunk = true) {v : ℕ}
    (hv : v ∈ P875.sliceLabels p false) {k : ℕ} {q : MosaicPiece x} (hq' : (finiteMosaicPieces x P h m)[k]? = some q) (hc : q.request.isChunk = false) (hU : Uses q v) : q.cell ⊆ Inside p := by
  obtain ⟨b,cb,l',z,g1,g2,g3,g4,g5,g6⟩ := use_state H hq' hc hU
  refine g6.trans ?_
  obtain ⟨u,hu,hui⟩ := slice_opens H hp hq hv
  have hvalid := H.2.1 p (List.mem_of_getElem? hp)
  obtain ⟨hdz,huz⟩ := (rim_iff g3 g4 hu).1 g5
  obtain ⟨dz,hdz,hdv⟩ := hdz
  have hcen : flagInclusion (representative x.2.1.1.1).1.val u P874.centre ∈ p.cell := hui ⟨_,rfl⟩
  by_cases hj : p.request.isJump = true
  · obtain ⟨a,c,l,y,e,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := jump_data hp hvalid hj
    obtain ⟨⟨s,runs,hs⟩,hP,-⟩ := a9 hq
    have hI : Inside p = e.child.cell := by
      unfold Inside
      cases hr : p.request <;> rw [hr] at hj <;> simp [MosaicRequest.isJump] at hj <;> simp [a8]
    rw [hI]
    have hcell : ∃ lo hi, p.cell = (facePanel x.2.1 y e).slice lo hi := by
      unfold MosaicPiece.cell
      rw [← hP]
      cases hr : p.request <;> rw [hr] at hj hq <;> simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hq <;> exact ⟨_,_,rfl⟩
    obtain ⟨lo,hi,hcell⟩ := hcell
    have hu' : (.inl u : TutteSide (representative x.2.1.1.1)) ∈ At x a l := by
      refine (exposed_at a1 a3 a2 ?_).1
      unfold exposedOperation
      rw [hs]
      rw [hcell] at hcen
      obtain ⟨t,⟨j,j1,j2,j3⟩,hy⟩ := mem_iUnion₂.1 hcen
      exact .inl (mem_iUnion₂.2 ⟨t,⟨j,Nat.zero_le _,panel_bound hs j,j3⟩,hy⟩)
    -- the slot stands on the rim of the child
    obtain ⟨⟨ρ,-,F⟩,F2,-⟩ := P1646.Gap5_of.2 x a l y e s runs a2 a3 hs
    have hsum : e.child.boundary.length = runs.sum := by rw [P656.boundary_length]; exact (P1172.event_face a4 hs).2.1.symm
    have hO : (facePanel x.2.1 y e).outer = runs.length := by obtain ⟨-,-,h1,-⟩ := P1351.panel_face hs a4; exact h1
    have hvb : v ∈ e.child.boundary := by
      have hv' : v ∈ (p.panel.interface p.outerStart p.outerStop false).map Prod.fst := hv
      rw [hP] at hv'
      have h1 := iface_all (fun j => hO ▸ panel_bound hs j) hv'
      rw [(F 0 runs.length (Nat.zero_le _) le_rfl).2] at h1
      have hpos : ∀ r, (runs.sum - r) % runs.sum < runs.sum ∨ runs.sum = 0 := fun r => (Nat.eq_zero_or_pos runs.sum).symm.imp (Nat.mod_lt _) id
      split_ifs at h1
      · refine arc_mem (fun r h2 _ => ?_) h1
        rw [hsum]; rw [F2] at h2
        exact (hpos r).resolve_right (by omega)
      · refine arc_mem (fun r h2 _ => ?_) h1
        rw [hsum]
        exact (hpos r).resolve_right (by omega)
    obtain ⟨d,hd,hdv'⟩ := P874.boundary_side hvb
    obtain rfl := P656.sideNumber_injective (hdv'.trans hdv.symm)
    exact behind_ring a1 g1 a3 hd hu' g2 hdz huz
  · obtain ⟨t,t',hr⟩ : ∃ t t', p.request = .central t t' := by
      cases hr : p.request <;> rw [hr] at hj hq <;> simp [MosaicRequest.isJump, MosaicRequest.isChunk] at hj hq ⊢
    obtain ⟨pair,hpair⟩ := cut_of g1
    have hc0 : mosaicCaller x [0] = some (freshCaller x.2.1 pair.2 true) := by simp [mosaicCaller, hpair, descendMosaicCaller]
    have hP : p.panel = centralPanel x := by unfold MosaicPiece.panel; rw [hr]
    have hI : Inside p = pair.2.cell := by unfold Inside; rw [hr]; simp only [hc0]; rfl
    rw [hI]
    have hv' : v ∈ (p.panel.interface p.outerStart p.outerStop false).map Prod.fst := hv
    have hvb : v ∈ pair.2.boundary := by
      have hsum : pair.2.boundary.length = palmRed x := by rw [P656.boundary_length]; exact (P874.central_split x hpair).2.2.1
      rw [hP] at hv'
      have h2 := hvalid.2.2.2
      rw [hr] at h2
      obtain ⟨-,-,-,-,-,-,h3,h4⟩ := h2
      have h1 := hv'
      rw [((P1646.Gap5_of.1 x pair hpair).1 _ _ h3.le h4).2] at h1
      refine arc_mem (fun r h2 _ => ?_) h1
      have h5 := P1648.inner_mono (centralPanel x) h4
      rw [(P1646.Gap5_of.1 x pair hpair).2 (by omega)] at h5
      rw [hsum]
      exact Nat.mod_lt _ (by omega)
    obtain ⟨d,hd,hdv'⟩ := P874.boundary_side hvb
    obtain rfl := P656.sideNumber_injective (hdv'.trans hdv.symm)
    have hdr : d ∈ nameDarts x [0] := by rw [(root_darts hpair).2]; exact hd
    have hdb : d ∈ nameDarts x b := st_sub g1 l' ⟨z,g2,hdz⟩
    rcases under_root b with h1 | h1
    · refine (disjoint_left.1 (P874.central_split x hpair).1 ?_ hd).elim
      rw [← (root_darts hpair).1]
      exact (under_some h1 g1).choose_spec.2 hdb
    · obtain ⟨c0,h2,-,h3⟩ := under_cell h1 g1
      cases hc0.symm.trans h2
      exact h3

/-- **All pieces**: a piece which uses an inner slot of another slice lies behind the ring, and the edge of the slot lies in it. -/
theorem use_behind (H : finiteMosaicAdmissible x P h m) {i : ℕ} {p : MosaicPiece x} (hp : (finiteMosaicPieces x P h m)[i]? = some p) (hq : p.request.isChunk = true) {v : ℕ}
    (hv : v ∈ P875.sliceLabels p false) {k : ℕ} (hk : k ≠ i) {q : MosaicPiece x} (hq' : (finiteMosaicPieces x P h m)[k]? = some q) (hU : Uses q v) : q.cell ⊆ Inside p ∧ P1685.On q v := by
  have hc : q.request.isChunk = false := by
    by_contra hc
    have hc : q.request.isChunk = true := by simpa using hc
    have hv' : ∃ o, v ∈ P875.sliceLabels q o := by
      rcases hU with ⟨-,h1⟩ | ⟨h1,-⟩ | ⟨a,t,z,h1,-⟩
      · exact h1
      · cases hr : q.request <;> rw [hr] at h1 hc <;> simp [MosaicRequest.isChunk, MosaicRequest.isSweep] at h1 hc
      · rw [h1] at hc; cases hc
    obtain ⟨o,hv'⟩ := hv'
    obtain ⟨u,hu,h1⟩ := slice_opens H hp hq hv
    obtain ⟨u',hu',h2⟩ := slice_opens H hq' hc hv'
    obtain ⟨r1,e1⟩ := piece_read hp
    obtain ⟨r2,e2⟩ := piece_read hq'
    have h3 := ((adm_of H).apart i _ k _ r1 r2 hk.symm).2 u
    rw [← e1, ← e2] at h3
    exact h3 ⟨h1,hu.unique hu' ▸ h2⟩
  refine ⟨below_of_use H hp hq hv hq' hc hU,?_⟩
  have hvq := H.2.1 q (List.mem_of_getElem? hq')
  rcases hU with ⟨h1,-⟩ | ⟨h1,z,w,h2,h3,h4⟩ | ⟨a,t,z,h1,h2,h3⟩
  · rw [hc] at h1; cases h1
  · obtain ⟨a,c,l,r,z',w',-,-,-,-,-,g6,g7,-,g9⟩ := sweep_data hq' hvq h1
    cases h2.symm.trans g6
    cases h3.symm.trans g7
    exact g9 v h4
  · obtain ⟨d,⟨b,rfl⟩,hd⟩ := P874.boundary_side h3
    refine ⟨⟨_,hd⟩,P1312.lies_of hd fun y hy => ?_⟩
    unfold MosaicPiece.cell
    rw [h1, h2]
    exact P872.mem_edge b hy

end CriticalFK.P2173
#print axioms CriticalFK.P2173.use_behind
