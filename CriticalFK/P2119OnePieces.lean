import CriticalFK.P2119OneTree

/-! P2119 (after P1971): the pieces of the chart are the same under the two tapes, up to frames which nobody reads; so the chart is admissible again. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119.One
open I01 S03 S08 S48 P656 P659 P873 P865 P1920 P564 P1404
open P1302 (callers entered readsTarget setTape stopStep childStep targetIndex)
open H22 (Shows)

variable {N : ℕ}
variable {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {w : Tape M} {u : Seeds}
  {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {D : Bool → EmbeddedDisk (ST1.representative M)}
  (S : Setting c N P m (tapeAt M t w) u D)

theorem request_caller {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) : r.address ∈ callers c :=
  List.mem_dedup.2 (List.mem_flatMap.2 ⟨r, List.mem_of_getElem? hi, P1302.self_ancestor _⟩)

include S

theorem fresh_at {a : S12.Address} (ha : a ∈ callers c) : isFresh (tapeAt M t (w.1, u)) a = isFresh (tapeAt M t w) a := by
  obtain ⟨d, d', T⟩ := twin S ha
  exact fresh_congr (by rw [T.old, show mosaicCaller (tapeAt M t (w.1, u)) a = some d' from T.new]; exact congrArg some T.fresh)

theorem fresh_reads {i : ℕ} {a : S12.Address} (hi : (mosaicRequests c.key.requests)[i]? = some (.fresh a)) : readsTarget c a := by
  obtain ⟨-, -, -, d, -, -, -, -, r, hr, h1, h2, h3, h4⟩ := (adm_of S.whole.1.1).valid i _ hi
  exact ⟨r, hr, h1, h3, h4⟩

theorem soft_piece {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) :
    Soft (u := w) (v := (w.1, u)) (readMosaicPiece (tapeAt M t w) P (mosaicRequests c.key.requests) m i r)
      (readMosaicPiece (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m i r) := by
  have hv := (adm_of S.whole.1.1).valid i r hi
  have ha := request_caller hi
  have hf := fresh_at S ha
  have hlast := last_stop (x := tapeAt M t w) (P := P) (m := m) hi
  have hsame : ∀ {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t (w.1, u))}, p' = conv w (w.1, u) p →
      isFresh (tapeAt M t (w.1, u)) p.request.address = isFresh (tapeAt M t w) p.request.address → Soft p p' := by
    rintro p p' rfl h; exact .hard p h
  cases r with
  | fresh a =>
    refine hsame ?_ hf
    have hs := state_same S ha (.inl (fresh_reads S hi)) (Nat.zero_le _)
    exact congrArg (fun z => (⟨.fresh a, 0, 0, z, z, [], 0, 0⟩ : MosaicPiece (tapeAt M t (w.1, u)))) hs
  | central s v =>
    have ha : [] ∈ callers c := ha
    obtain ⟨d, d', T⟩ := twin S ha
    have h1 : mosaicCaller (tapeAt M t w) [] = some d := T.old
    have h2 : mosaicCaller (tapeAt M t (w.1, u)) [] = some d' := T.new
    have hd : diskOf (mosaicState (tapeAt M t (w.1, u)) [] 0) = diskOf (mosaicState (tapeAt M t w) [] 0) := by
      rw [P1404.state_zero, P1404.state_zero, h1, h2]; exact congrArg some T.disk
    have h3 : isFresh (tapeAt M t w) [] = true := by
      obtain ⟨pair, hp, h⟩ := Option.bind_eq_some_iff.mp h1
      unfold isFresh; rw [h1, ← Option.some.inj h]; rfl
    exact .central s v 0 _ _ _ _ _ _ _ hd hd h3 (hf.trans h3)
  | sweep a s v =>
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := hv
    have hr : readsTarget c a := (request_reads hi (by intro h; cases h) (by intro _ _ h; cases h)).2
    have h3' : requestStep (tapeAt M t w) P (mosaicRequests c.key.requests) m a s < requestStep (tapeAt M t w) P (mosaicRequests c.key.requests) m a v := h3
    have hlast : requestStep (tapeAt M t w) P (mosaicRequests c.key.requests) m a v ≤ stopStep c (tapeAt M t w) P m a := hlast
    have t1 : requestStep (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m a s = _ := (time_same S h1).2
    have t2 : requestStep (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m a v = _ := (time_same S h2).2
    have s1 : mosaicState (tapeAt M t (w.1, u)) a _ = _ := state_same S ha (.inl hr) (h3'.le.trans hlast)
    have s2 : mosaicState (tapeAt M t (w.1, u)) a _ = _ := state_same S ha (.inl hr) hlast
    obtain ⟨-, -, -, -, s3⟩ := view S ha (.inl hr)
    have s3 := take_down (A := PeelEvent (ST1.representative M)) s3 hlast
    refine hsame ?_ hf
    simp only [readMosaicPiece, MosaicRequest.address, conv, t1, t2, s1, s2]
    refine congrArg (fun e => (⟨.sweep a s v, _, _, _, _, e, 0, 0⟩ : MosaicPiece (tapeAt M t (w.1, u)))) ?_
    have hdt : ∀ N : List (PeelEvent (ST1.representative M)), ∀ l r, (N.drop l).take (r - l) = (N.take r).drop l := fun N l r => by
      rw [List.drop_take]
    exact (hdt _ _ _).trans ((congrArg (List.drop _) s3).trans (hdt _ _ _).symm)
  | terminal a s =>
    obtain ⟨-, -, -, h1, h2⟩ := hv
    have t1 : requestStep (tapeAt M t (w.1, u)) P (mosaicRequests c.key.requests) m a s = _ := (time_same S h1).2
    have hlast : requestStep (tapeAt M t w) P (mosaicRequests c.key.requests) m a s ≤ stopStep c (tapeAt M t w) P m a := hlast
    by_cases hr : Shows c a (poolBirth (tapeAt M t w) a)
    · have s1 : mosaicState (tapeAt M t (w.1, u)) a _ = _ := state_same S ha hr hlast
      refine hsame ?_ hf
      simp only [readMosaicPiece, MosaicRequest.address, conv, t1, s1]
    · -- a birth which is kept whole
      have hs : s = .start := by
        by_contra hs
        exact hr (.inl (request_reads hi (by intro h; cases h; exact hs rfl) (by intro _ _ h; cases h)).2)
      have hb : isFresh (tapeAt M t w) a = true :=
        (birth_iff S.whole ha).2 (Eq.symm (not_not.1 fun h => hr (.inr h)))
      subst hs
      have ha : a ∈ callers c := ha
      obtain ⟨d, d', T⟩ := twin S ha
      have hd : diskOf (mosaicState (tapeAt M t (w.1, u)) a 0) = diskOf (mosaicState (tapeAt M t w) a 0) := by
        rw [P1404.state_zero, P1404.state_zero, T.old, show mosaicCaller (tapeAt M t (w.1, u)) a = some d' from T.new]; exact congrArg some T.disk
      exact Soft.start a .start 0 _ _ [] 0 0 _ _ hd hd hb (hf.trans hb)
  | bridge a ε =>
    refine hsame ?_ (by rw [request_eq]; exact hf)
    cases hj : mosaicJump (tapeAt M t w) a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_same S hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, u)) a P ε false (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, u)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]
  | face a ε =>
    refine hsame ?_ (by rw [request_eq]; exact hf)
    cases hj : mosaicJump (tapeAt M t w) a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_same S hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, u)) a P ε true (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, u)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]
  | chunk a ε s v =>
    refine hsame ?_ (by rw [request_eq]; exact hf)
    cases hj : mosaicJump (tapeAt M t w) a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := jump_same S hi rfl hj (by simp only [readMosaicPiece, MosaicRequest.address, hj])
      have h1 : mosaicJump (tapeAt M t (w.1, u)) a P ε true (m.2[i]?.getD 0) = some (j, e) := h1
      have h2 : mosaicState (tapeAt M t (w.1, u)) a j = mosaicState (tapeAt M t w) a j := h2
      simp only [readMosaicPiece, MosaicRequest.address, conv, hj, h1, h2]

theorem all_soft : List.Forall₂ (Soft (u := w) (v := (w.1, u))) (finiteMosaicPieces (tapeAt M t w) P c.key.requests m)
    (finiteMosaicPieces (tapeAt M t (w.1, u)) P c.key.requests m) := by
  unfold finiteMosaicPieces
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  rintro ⟨r, i⟩ hr
  exact soft_piece S (List.mem_zipIdx_iff_getElem?.1 hr)

theorem valid_new {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t (w.1, u))} (h : Soft p p')
    (hv : p.Valid P (mosaicRequests c.key.requests) m) (hp : p.request ∈ mosaicRequests c.key.requests) :
    p'.Valid P (mosaicRequests c.key.requests) m := by
  by_cases hf : ∃ a, p.request = .fresh a
  · obtain ⟨a, hf⟩ := hf
    have hf' := h.request.trans hf
    obtain ⟨h1, h2, h3, h4⟩ := hv
    refine ⟨h1, by rw [Soft.isSome h.before]; exact h2, by rw [Soft.isSome h.after]; exact h3, ?_⟩
    rw [hf] at h4
    rw [hf']
    obtain ⟨d, h5, h6, -, -, h7⟩ := h4
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (hf ▸ hp)
    obtain ⟨d0, d', T⟩ := twin S (request_caller hi)
    obtain rfl := Option.some.inj (T.old.symm.trans h5)
    exact ⟨d', T.new, T.fresh.trans h6, (S.inside _).1, (S.inside _).2, h7⟩
  · exact h.valid (fun s hs => (time_same S hs).1) (fun a ha => absurd ⟨a, ha⟩ hf) hv

theorem interior_new (h0 : (finiteMosaic (tapeAt M t w) P c.key.requests m).Interior) :
    (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).Interior := by
  have R := all_soft S
  intro op ho
  change op ∈ (finiteMosaicPieces (tapeAt M t (w.1, u)) P c.key.requests m).zipIdx.map (fun q => q.1.instruction P m q.2) at ho
  obtain ⟨⟨p', i⟩, hm, rfl⟩ := List.mem_map.1 ho
  have hm := List.mem_zipIdx_iff_getElem?.1 hm
  rcases rel_get R i with ⟨-, h2⟩ | ⟨p, q, h1, h2, hp⟩
  · rw [h2] at hm; cases hm
  obtain rfl := Option.some.inj (h2.symm.trans hm)
  by_cases hf : ∃ a, p.request = .fresh a
  · obtain ⟨a, hf⟩ := hf
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (hf ▸ P1115.piece_request (List.mem_of_getElem? h1))
    obtain ⟨d, d', T⟩ := twin S (request_caller hj)
    have hn : mosaicCaller (tapeAt M t (w.1, u)) a = some d' := T.new
    dsimp only
    unfold MosaicPiece.instruction
    rw [hp.request, hf]
    dsimp only
    rw [hn]
    exact S.inside _
  · have h3 : q.instruction P m i = p.instruction P m i := hp.instruction i fun a ha => absurd ⟨a, ha⟩ hf
    dsimp only
    rw [h3]
    exact h0 _ (List.mem_map.2 ⟨(p, i), List.mem_zipIdx_iff_getElem?.2 h1, rfl⟩)

omit S in
theorem reuse_congr {H K : S12.Mosaic} (hs : ∀ i : ℕ, ((H.schedule[i]?).map fun o : S12.MosaicInstruction => (o.polygon, o.isTerminal)) =
    (K.schedule[i]?).map fun o : S12.MosaicInstruction => (o.polygon, o.isTerminal)) (hl : H.schedule.length = K.schedule.length)
    (hu : K.NoTerminalReuse) : H.NoTerminalReuse := by
  intro i j hi hj hij hterm
  have ei := hs i
  have ej := hs j
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)] at ei
  rw [List.getElem?_eq_getElem hj, List.getElem?_eq_getElem (hl ▸ hj)] at ej
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ei ej
  rw [ei.1, ej.1]
  exact hu i j _ _ hij (ei.2.symm.trans hterm)

theorem length_new : (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).schedule.length =
    (finiteMosaic (tapeAt M t w) P c.key.requests m).schedule.length := by
  rw [P1115.schedule_length, P1115.schedule_length]
  exact (all_soft S).length_eq.symm

omit S in
theorem tag_soft {p : MosaicPiece (tapeAt M t w)} {p' : MosaicPiece (tapeAt M t (w.1, u))} (h : Soft p p') (i : ℕ) :
    ((p'.instruction P m i).polygon, (p'.instruction P m i).isTerminal) = ((p.instruction P m i).polygon, (p.instruction P m i).isTerminal) := by
  cases h with
  | hard => exact Prod.ext (P1115.polygon_conv P m i p).1 (P1115.polygon_conv P m i p).2
  | central => rfl
  | start => rfl

theorem reuse_new (h0 : (finiteMosaic (tapeAt M t w) P c.key.requests m).NoTerminalReuse) :
    (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).NoTerminalReuse := by
  refine reuse_congr (fun i => ?_) (length_new S) h0
  rw [P1115.schedule_tag, P1115.schedule_tag]
  exact soft_get (all_soft S) _ _ (fun _ _ hp => tag_soft hp i) i

omit S in
/-- One name for one disk. -/
theorem prefix_caller (h0 : [] ∈ callers c) {r : MosaicRequest} (hr : r ∈ mosaicRequests c.key.requests) (j : ℕ) : r.address.take j ∈ callers c := by
  by_cases h : r.address.take j = []
  · rw [h]; exact h0
  · exact P1596.mem_callers.2 ⟨r, hr, P1596.mem_ancestors.2 ⟨List.take_prefix _ _, .inl h⟩⟩

theorem admissible_new : finiteMosaicAdmissible (tapeAt M t (w.1, u)) P c.key.requests m := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, ⟨d1, d2, d3⟩, h10⟩ := S.whole.1.1
  have R := all_soft S
  have hp : (finiteMosaic (tapeAt M t (w.1, u)) P c.key.requests m).predecessor = (finiteMosaic (tapeAt M t w) P c.key.requests m).predecessor :=
    funext fun i => soft_pred R i
  refine ⟨h1, fun p' hp' => ?_, rel_pairwise (fun a b => a.separate b) R h3, ?_, interior_new S h5, ?_, reuse_new S h7, h8, ⟨?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    exact valid_new S hs (h2 p hp) (P1115.piece_request hp)
  · refine eq_univ_of_forall fun y => ?_
    have hy : y ∈ ⋃ p ∈ finiteMosaicPieces (tapeAt M t w) P c.key.requests m, p.cell := h4 ▸ mem_univ y
    obtain ⟨p, hm, hy⟩ := mem_iUnion₂.1 hy
    obtain ⟨p', hm', hs⟩ := rel_mem' R hm
    exact mem_iUnion₂.2 ⟨p', hm', hs.cell.symm ▸ hy⟩
  · unfold S12.Mosaic.Ordered; rw [length_new S, hp]; exact h6
  · exact rel_pairwise (fun a b h => by rw [a.owned, b.owned]; exact h) R d1
  · intro p' hp' a s hr
    obtain ⟨p, hp, hs⟩ := rel_mem R hp'
    obtain ⟨z, hz, hz'⟩ := d2 p hp a s (hs.request.symm.trans hr)
    have h3 := hs.after
    rw [hz] at h3
    obtain ⟨z', h4, h5⟩ := Option.map_eq_some_iff.1 h3
    exact ⟨z', h4, by rw [h5]; exact hz'⟩
  · exact rel_pairwise (fun a b => a.apart b) R d3
  · intro r hr s hs i hi j hj d e hd he hk
    obtain ⟨d1, d1', T1⟩ := twin S (prefix_caller (blue_used S.whole) hr i)
    obtain ⟨e1, e1', T2⟩ := twin S (prefix_caller (blue_used S.whole) hs j)
    obtain rfl := Option.some.inj (T1.new.symm.trans hd)
    obtain rfl := Option.some.inj (T2.new.symm.trans he)
    refine h10 r hr s hs i hi j hj d1 e1 T1.old T2.old ?_
    rw [← T1.disk, ← T2.disk]; exact hk

end CriticalFK.P2119.One
