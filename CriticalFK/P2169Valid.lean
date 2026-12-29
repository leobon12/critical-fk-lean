import CriticalFK.P2169Late

/-! P2169, part 3: every request which asks for a part finds a valid piece from some size on (`valid_ev`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2169
open I01 P873 P865 P1995 P598 P1548
open P1302 (callers childStep)
open P2151 (blank)
open P1598 (rq pc pc_request)
open P1153 (path G T T_atTop)
open P2036 (nd)
open P1374 (At)
open P2067 (JumpIs CutAt)

/-- Two places of a long ring are in different slots. -/
theorem floor_lt {N : ℕ} {φ ψ : ℝ} (h0 : 0 ≤ φ) (h : 1 < N * (ψ - φ)) : ⌊(N : ℝ) * φ⌋₊ < ⌊(N : ℝ) * ψ⌋₊ := by
  refine Nat.lt_of_succ_le (Nat.le_floor ?_)
  have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg N) h0)
  push_cast
  linarith

theorem floor_top {N : ℕ} {ψ : ℝ} (h : ψ ≤ 1) : ⌊(N : ℝ) * ψ⌋₊ ≤ N :=
  Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg N) h)

/-- A state stands inside of the trace. -/
theorem state_len {x : PalmSample} {a : S12.Address} {i : ℕ} {z} (h : requestState x a i = some z) : i ≤ (requestTrace x a).length := by
  rcases Nat.eq_zero_or_pos i with rfl | h0
  · exact Nat.zero_le _
  cases hc : finiteCaller x a with
  | none => simp [requestState, hc] at h
  | some c =>
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, h0.ne', ite_false] at h
    obtain ⟨e,he,-⟩ := Option.map_eq_some_iff.1 h
    have h1 := (List.getElem?_eq_some_iff.1 he).1
    simp only [requestTrace, hc, Option.map_some, Option.getD_some]
    omega

/-- The cuts of a ring. -/
theorem cut_data {u : MosaicMarks} {t : MosaicTime} {e : Cut} (hr : ReadsCut u t e) (he : e.Inner) : mosaicTime u t = e.pos ∧ 0 ≤ e.pos ∧ e.pos ≤ 1 ∧ t.isJumpCut = false := by
  obtain ⟨h1,h2,h3⟩ := P2137.cut_time (P2151.ring_cut hr he)
  refine ⟨h1,h2,h3,?_⟩
  cases t <;> first | rfl | (cases e <;> exact hr.elim)

variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {h : ℕ} {u : MosaicMarks}

theorem blue_top (S : P1860.Fit y ω) : Tendsto (fun j => (palmBlue (y.primary.finite j ω) : ℝ)) atTop atTop := by
  have g := S.sam.fine.base
  refine (g.blue.pos_mul_atTop g.len g.scale).congr' ?_
  filter_upwards [g.scale.eventually_gt_atTop 0] with j hj
  exact div_mul_cancel₀ _ hj.ne'

/-- A cut of a clock is a legal time. -/
theorem time_ev (S : P1860.Fit y ω) {A a : S12.Address} (hA : TreeName (surfaceInput y ω) A a) {late : Bool} {t : MosaicTime} {s : ℝ≥0} (ht : t.Interior u)
    (H : CutAt (surfaceInput y ω) (mosaicRequests h) u A a late t s) : ∀ᶠ j in atTop, ValidTime (y.primary.finite j ω) (y.primary.scale j) (mosaicRequests h) u A t := by
  have hf := P2136.follows_of S A a hA
  cases t with
  | start => exact .of_forall fun j => ⟨ht,by simp,by simp⟩
  | stop => exact H.elim
  | mark lo hi k => exact .of_forall fun j => ⟨ht,by simp,by simp⟩
  | beforeJump i | afterJump i =>
    obtain ⟨-,n,k,H⟩ := H
    obtain ⟨-,I,-,h1,-⟩ := P2136.jump_step S hf H
    filter_upwards [h1] with j h1
    refine ⟨ht,by simp,fun i' hi' => ?_⟩
    simp only [reduceCtorEq, MosaicTime.beforeJump.injEq, MosaicTime.afterJump.injEq, false_or, or_false] at hi'
    rw [← hi', h1]; rfl

/-- A late cut which is not the start is positive. -/
theorem cut_pos {v : SurfaceInput} {q : MosaicRequests} {A a : S12.Address} {t : MosaicTime} {s : ℝ≥0} (H : CutAt v q u A a true t s) (ht : t ≠ .start) : 0 < s := by
  cases t with
  | start => exact absurd rfl ht
  | stop => exact H.elim
  | mark lo hi k => exact H.2.1
  | beforeJump i => exact absurd H.1 (by simp)
  | afterJump i =>
    obtain ⟨-,n,k,_,_,_,-,-,-,-,-,_,_,-,-,-,h,-⟩ := H
    exact h

section kinds
variable (S : P1860.Fit y ω) (hB : ∀ a, P2110.Busy (P1160.val (y.primary.limit ω) a)) {n : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[n]? = some r) (hb : ∀ t ∈ r.times, t.Interior u)
include S hB hr hb

theorem sweep_valid {a : S12.Address} {e f : Stop} (hP : Proper (surfaceInput y ω) (.sweep a e f)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.sweep a e f)) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  have g := S.sam.fine.base
  obtain ⟨A,t,t',h1,hA,h3,h4⟩ := hR
  cases hr.symm.trans h1
  obtain ⟨s,s',p,p1,p2,p3,p4,p5⟩ := hP
  have hf := P2136.follows_of S A a hA
  have c1 := P2151.cut_from S hB h3 p2
  have c2 := P2151.cut_to S hB h4 p3
  obtain ⟨f1,⟨l1,-⟩,e1⟩ := P2136.cut_stop S hf c1
  obtain ⟨f2,⟨l2,-⟩,e2⟩ := P2136.cut_stop S hf c2
  have a2 := P2136.alive_life S ⟨p,p1,p5⟩
  have a1 : (s : ℝ) < _ := lt_trans (NNReal.coe_lt_coe.2 p4) a2
  filter_upwards [hf,e1,e2,P2136.state_ev S a1 l1,P2136.state_ev S a2 l2,P1374.lt_ev g tendsto_id l1 l2 (NNReal.coe_lt_coe.2 p4),g.scale.eventually_gt_atTop 0,
    time_ev S hA (hb t (by simp [MosaicRequest.times])) c1,time_ev S hA (hb t' (by simp [MosaicRequest.times])) c2] with j k0 k1 k2 ⟨z,k3⟩ ⟨z',k4⟩ k5 k6 k7 k8
  have k5 : f1 j < f2 j := k5
  have hl := state_len k4
  rw [← P873.state_same k0] at k3 k4
  rw [← P1374.trace_same k0] at hl
  unfold MosaicPiece.Valid
  rw [pc_request]
  change _ ∧ (mosaicState _ A (requestStep _ _ _ _ A t)).isSome = true ∧ (mosaicState _ A (requestStep _ _ _ _ A t')).isSome = true ∧ _ ∧ _ ∧ requestStep _ _ _ _ A t < requestStep _ _ _ _ A t' ∧
    (((mosaicTrace _ A).drop (requestStep _ _ _ _ A t)).take (requestStep _ _ _ _ A t' - requestStep _ _ _ _ A t)).length = requestStep _ _ _ _ A t' - requestStep _ _ _ _ A t
  have k1' : requestStep (y.primary.finite j ω) (y.primary.scale j) (rq (blank h)) u A t = f1 j := k1
  have k2' : requestStep (y.primary.finite j ω) (y.primary.scale j) (rq (blank h)) u A t' = f2 j := k2
  rw [k1', k2', k3, k4]
  refine ⟨k6,rfl,rfl,k7,k8,k5,?_⟩
  rw [List.length_take, List.length_drop]
  omega

theorem rest_valid {a : S12.Address} {e : Stop} (hP : Proper (surfaceInput y ω) (.rest a e)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.rest a e)) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  have g := S.sam.fine.base
  obtain ⟨A,t,h1,hA,h3⟩ := hR
  cases hr.symm.trans h1
  obtain ⟨s,p,p1,p2,p5,-⟩ := hP
  have hf := P2136.follows_of S A a hA
  have c1 := P2151.cut_from S hB h3 p2
  obtain ⟨f1,⟨l1,-⟩,e1⟩ := P2136.cut_stop S hf c1
  have pos : ∀ᶠ j in atTop, t ≠ .start → 0 < f1 j := by
    by_cases ht : t = .start
    · exact .of_forall fun j h => absurd ht h
    · have h0 : (0:ℝ) < s := NNReal.coe_pos.2 (cut_pos c1 ht)
      filter_upwards [l1.eventually_const_lt h0] with j hj _
      exact Nat.pos_of_ne_zero fun h => by simp [h] at hj
  filter_upwards [hf,e1,P2136.state_ev S (P2136.alive_life S ⟨p,p1,p5⟩) l1,pos,g.scale.eventually_gt_atTop 0,time_ev S hA (hb t (by simp [MosaicRequest.times])) c1] with j k0 k1 ⟨z,k3⟩ k5 k6 k7
  rw [← P873.state_same k0] at k3
  unfold MosaicPiece.Valid
  rw [pc_request]
  change _ ∧ (mosaicState _ A (requestStep _ _ _ _ A t)).isSome = true ∧ (mosaicState _ A (requestStep _ _ _ _ A t)).isSome = true ∧ _ ∧ (_ → 0 < requestStep _ _ _ _ A t)
  have k1' : requestStep (y.primary.finite j ω) (y.primary.scale j) (rq (blank h)) u A t = f1 j := k1
  rw [k1', k3]
  exact ⟨k6,rfl,rfl,k7,k5⟩

theorem bridge_valid {a : S12.Address} {i : ℕ} (hP : Proper (surfaceInput y ω) (.bridge a i)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.bridge a i)) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  obtain ⟨r',f,ε,k,τ,q1,-,q3,q4,q5,q6⟩ := jump_read S hB (.inl rfl) hP hR
  cases hr.symm.trans q1
  obtain ⟨A,ε',h1,-⟩ := hR
  cases hr.symm.trans h1
  cases q3
  obtain ⟨I,-,H⟩ := jump_ev S hr rfl q4 q6
  filter_upwards [H,P2136.follows_of S _ a q4,S.sam.fine.base.scale.eventually_gt_atTop 0] with j ⟨e,g1,g2,_⟩ g3 g4
  obtain ⟨z,hz⟩ := P2136.state_at g1
  rw [← P873.state_same g3] at hz
  obtain ⟨-,-,b1,b2,b3⟩ := piece_jump (h := h) (r := .bridge A ε) rfl g2
  unfold MosaicPiece.Valid
  rw [pc_request, b1, b2, b3, hz]
  exact ⟨g4,rfl,rfl,q5,rfl⟩

theorem slice_valid {a : S12.Address} {i : ℕ} {e f : Cut} (hP : Proper (surfaceInput y ω) (.slice a i e f)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.slice a i e f)) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  have g := S.sam.fine.base
  have F := P2066.facts_of S
  obtain ⟨r',f',ε,k,τ,q1,-,q3,q4,q5,q6⟩ := jump_read S hB (.inr ⟨e,f,rfl⟩) hP hR
  cases hr.symm.trans q1
  obtain ⟨A,ε',t,t',h1,-,-,h4,h5⟩ := hR
  cases hr.symm.trans h1
  cases q3
  obtain ⟨-,c1,c2,c3⟩ := hP
  obtain ⟨a1,a2,a3,a4⟩ := cut_data h4 c1
  obtain ⟨b1,b2,b3,b4⟩ := cut_data h5 c2
  have hG : 0 < |G (path (nd (surfaceInput y ω) a)) τ| := by
    obtain ⟨_,_,_,-,-,-,-,-,b⟩ := id q6
    exact abs_pos.2 (F.jump_of b).1
  set γ := |G (path (nd (surfaceInput y ω) a)) τ|
  obtain ⟨I,hI,H⟩ := jump_ev S hr rfl q4 q6
  have hbig := (g.scale.const_mul_atTop (show 0 < γ / 2 * (f.pos - e.pos) from mul_pos (half_pos hG) (sub_pos.2 c3))).eventually_gt_atTop 1
  filter_upwards [H,P2136.follows_of S _ a q4,g.scale.eventually_gt_atTop 0,hI.size g (F.tree.node a) (show 0 < γ / 4 by positivity),g.ring a (γ / 4) (by positivity),hbig] with j ⟨ev,g1,g2,_⟩ g3 g4 g5 g6 g7
  obtain ⟨z,hz⟩ := P2136.state_at g1
  rw [← P873.state_same g3] at hz
  obtain ⟨-,-,d1,d2,d3⟩ := piece_jump (h := h) (r := .chunk A ε t t') rfl g2
  obtain ⟨sd,runs,hs⟩ : ∃ s runs, ev.step = .face s runs := by
    have g2' := g2
    unfold mosaicJump at g2'
    obtain ⟨l,w1,w2⟩ := Option.bind_eq_some_iff.1 g2'
    obtain ⟨ev',w3,w4⟩ := Option.bind_eq_some_iff.1 w2
    cases w4
    exact P1481.jump_isFace (List.mem_of_getElem? w1) w3
  have near := P1481.outer_near g4 (by rw [← hs]; exact g5 ev g1) (g6 ev (List.mem_of_getElem? g1) sd runs hs)
  have hlen : 1 < (runs.length : ℝ) * (f.pos - e.pos) := by
    have h1 : γ / 2 ≤ runs.length / y.primary.scale j := by linarith [(abs_le.1 near).1]
    rw [le_div_iff₀ g4] at h1
    nlinarith [sub_pos.2 c3]
  have o1 : (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n (.chunk A ε t t')).outerStart = ⌊(runs.length : ℝ) * e.pos⌋₊ := by
    simp only [MosaicRequest.address] at g2
    simp [pc, readMosaicPiece, MosaicRequest.address, g2, hs, a1]
  have o2 : (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n (.chunk A ε t t')).outerStop = ⌊(runs.length : ℝ) * f.pos⌋₊ := by
    simp only [MosaicRequest.address] at g2
    simp [pc, readMosaicPiece, MosaicRequest.address, g2, hs, b1]
  unfold MosaicPiece.Valid
  rw [pc_request, d1, d2, d3, o1, o2, hz]
  exact ⟨g4,rfl,rfl,q5,hb t (by simp [MosaicRequest.times]),hb t' (by simp [MosaicRequest.times]),a4,b4,a1 ▸ a2,b1 ▸ b3,floor_lt a2 hlen,rfl,ev,by simp,sd,runs,hs,floor_top b3⟩

omit hB in
theorem central_valid {e f : Cut} (hP : Proper (surfaceInput y ω) (.central e f)) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n (.central e f)) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  obtain ⟨t,t',h1,h4,h5⟩ := hR
  cases hr.symm.trans h1
  obtain ⟨c1,c2,c3⟩ := hP
  obtain ⟨a1,a2,a3,a4⟩ := cut_data h4 c1
  obtain ⟨b1,b2,b3,b4⟩ := cut_data h5 c2
  filter_upwards [live_ev S (A := []) (a := []) rfl,S.sam.fine.base.scale.eventually_gt_atTop 0,((blue_top S).atTop_mul_const (sub_pos.2 c3)).eventually_gt_atTop 1] with j ⟨d,k1,_⟩ k2 k3
  have hz : (mosaicState (y.primary.finite j ω) [] 0).isSome = true := by simp [mosaicState, k1]
  unfold MosaicPiece.Valid
  rw [pc_request]
  refine ⟨k2,hz,hz,hb t (by simp [MosaicRequest.times]),hb t' (by simp [MosaicRequest.times]),a4,b4,a1 ▸ a2,b1 ▸ b3,?_,?_⟩
  · change ⌊(palmBlue _ : ℝ) * mosaicTime u t⌋₊ < ⌊(palmBlue _ : ℝ) * mosaicTime u t'⌋₊
    rw [a1, b1]; exact floor_lt a2 k3
  · change ⌊(palmBlue _ : ℝ) * mosaicTime u t'⌋₊ ≤ _
    rw [b1]; exact floor_top b3

/-- **Valid pieces.** -/
theorem valid_ev {P : Part} (hP : Proper (surfaceInput y ω) P) (hR : Reads (surfaceInput y ω) (mosaicRequests h) u n P) :
    ∀ᶠ j in atTop, (pc (blank h) (y.primary.finite j ω) (y.primary.scale j) u n r).Valid (y.primary.scale j) (rq (blank h)) u := by
  cases P with
  | sweep a e f => exact sweep_valid S hB hr hb hP hR
  | rest a e => exact rest_valid S hB hr hb hP hR
  | bridge a i => exact bridge_valid S hB hr hb hP hR
  | slice a i e f => exact slice_valid S hB hr hb hP hR
  | central e f => exact central_valid S hr hb hP hR

end kinds
end CriticalFK.P2169
