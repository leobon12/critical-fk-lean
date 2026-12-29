import CriticalFK.P1163Plan
import CriticalFK.P1291Tail
import CriticalFK.P1232Old
import CriticalFK.P494Geometry

/-! P1579: the entry of a terminal goes on with the route of its caller. The entry is `P1291.stopped`;
its trace is literally a tail of the trace of the caller. A label of the rim which has left the boundary
never comes back (`P1232.keep_caller`), so the detached callers are equal, not only their trees. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1579
open I01 S03 S08 S48 P490 P656 P799 P1291

section reroot
variable {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M)

theorem reroot_volume (i : ℕ) :
    diskVolume (D.rerootAt i).filling.2 = diskVolume D.filling.2 := by
  have key : ∀ E, E = D.rerootAt i → Nat.card (DiskDart E.filling.2) = Nat.card (DiskDart D.filling.2) := by
    intro E hE
    unfold EmbeddedDisk.rerootAt at hE
    split at hE
    · rename_i h; subst hE; exact Nat.card_congr h.choose_spec.choose
    · rw [hE]
  have hc := key _ rfl
  have h1 : (D.rerootAt i).filling.1 = D.filling.1 := by
    unfold EmbeddedDisk.rerootAt; split_ifs <;> rfl
  rw [P494.card_diskDart, P494.card_diskDart] at hc
  omega

theorem reroot_boundary {v : ℕ} (h : v ∈ D.boundary ∨ D.filling.1 = 0) :
    (D.rerootAt (D.boundary.idxOf v)).boundary ~r D.boundary := by
  rcases h with h | h
  · obtain ⟨E, r, h1, h2, -⟩ := rerooted_active D h
    rw [h1, atRoot_boundary D h2]
    exact (List.IsRotated.forall D.boundary _)
  · have h1 : (D.rerootAt (D.boundary.idxOf v)).filling.1 = D.filling.1 := by
      unfold EmbeddedDisk.rerootAt; split_ifs <;> rfl
    have e1 := List.eq_nil_of_length_eq_zero ((boundary_length D).trans h)
    have e2 := List.eq_nil_of_length_eq_zero ((boundary_length _).trans (h1.trans h))
    rw [e2, e1]
end reroot

variable {k : ℕ} {x : FiniteSample k}

/-- Every state of a route: valid, with the same target; its old labels are on its boundary. -/
theorem state_data {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    OldBoundary c.disk.boundary z.disk ∧
      ∀ t, c.target x = some t → z.Valid ∧ z.frame.target = t := by
  have h1 : P1232.Keep c.disk.boundary c.disk c.disk := ⟨P1232.old_self c hc.1, fun _ h _ => h⟩
  have start_target : ∀ t, c.target x = some t →
      (P872.start x c).Valid ∧ (P872.start x c).frame.target = t := by
    intro t ht
    have hm := hc.2.1 _ (target_spec ht).1
    refine ⟨by have := caller_initial hc ht; simpa [P872.start, ht] using this, ?_⟩
    show (frameAt _ _ (c.disk.boundary.idxOf ((c.target x).getD c.active))).target = _
    rw [ht, Option.getD_some, frameAt_target _ (List.idxOf_lt_length_iff.2 hm),
      List.getElem?_idxOf hm, Option.getD_some]
  unfold P872.before at hz
  split_ifs at hz with h0
  · obtain rfl := Option.some.inj hz
    exact ⟨h1.1, start_target⟩
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
    refine ⟨(P1232.keep_caller h1 (List.mem_of_getElem? ha)).2.1, fun t ht => ?_⟩
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) (P872.start x c) := by
      simp [callerTrace, ht, routeTrace, P872.start]
    rw [htr] at ha
    obtain ⟨h1, h2, -⟩ := trace_state _ _ _ _ ha
    exact ⟨h1, h2.trans (start_target t ht).2⟩

/-- The active slot of a state is on its boundary, or the disk is a point. -/
theorem state_active {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    z.frame.active ∈ z.disk.boundary ∨ z.disk.filling.1 = 0 := by
  cases ht : c.target x with
  | some t => exact .inl (valid_active ((state_data hc hz).2 t ht).1)
  | none =>
    have htr : callerTrace x c = [] := by simp [callerTrace, ht]
    unfold P872.before at hz
    split_ifs at hz with h0
    · obtain rfl := Option.some.inj hz
      rcases Nat.eq_zero_or_pos c.disk.filling.1 with hp | hp
      · exact .inr hp
      · left
        have hs : c.sourceIndex < c.disk.boundary.length := by
          rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
        have ha : (P872.start x c).frame.active = c.active := frameAt_active _ hs
        rw [ha]; exact hc.active hp
    · simp [htr] at hz

/-- The entry keeps the target. -/
theorem stopped_keeps {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {t : ℕ}
    (ht : c.target x = some t) : (stopped c z).target x = some t := by
  obtain ⟨hv, hf⟩ := (state_data hc hz).2 t ht
  obtain ⟨E, r, hE, hr⟩ := pointed_root hv
  have hrim : z.pointedDisk.boundary = frameRim z.frame := by rw [hE]; exact hr.rim hv
  have hact : (stopped c z).active = z.frame.active := by
    show z.pointedDisk.boundary[0]?.getD 0 = _
    rw [hrim]; rfl
  have hne : z.frame.active ≠ z.frame.target := by
    have := hv.2.1
    unfold SlotFrame.Valid SlotFrame.slots at this
    intro he
    rw [he] at this
    simp at this
  have hmem : t ∈ z.pointedDisk.boundary := by rw [hrim, ← hf]; simp [frameRim]
  have hhit : ∃ j, c.targetAt x j = some t := by
    have ht' := ht
    unfold FanCaller.target at ht'
    split_ifs at ht'
    exact ⟨_, ht'⟩
  obtain ⟨j, hj⟩ := hhit
  have hex : ∃ j, ∃ u, (stopped c z).targetAt x j = some u ∧ u ∈ (stopped c z).eligible ∧
      u ≠ (stopped c z).active :=
    ⟨j, t, hj, List.mem_filter.2 ⟨(target_spec ht).1, decide_eq_true hmem⟩,
      by rw [hact, ← hf]; exact hne.symm⟩
  obtain ⟨u, hu, -⟩ := Nat.find_spec hex
  have h : (stopped c z).target x = some u := by
    unfold FanCaller.target
    rw [dite_eq_left hex]
    exact hu
  obtain ⟨h1, -⟩ := stopped_target hc hz h
  rw [h, ← h1, ht]

/-- The trace of the entry is a tail of the trace of the caller, also without a target. -/
theorem stopped_tail {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    callerTrace x (stopped c z) = (callerTrace x c).drop l := by
  cases ht : c.target x with
  | some t => exact (stopped_trace hc hz (stopped_keeps hc hz ht)).1
  | none =>
    have h : (stopped c z).target x = none := by
      cases h : (stopped c z).target x with
      | none => rfl
      | some u => have := (stopped_target hc hz h).1; rw [ht] at this; cases this
    simp [callerTrace, ht, h]

/-- The old labels of the survivor stay on the boundary, also after the change of the root. -/
theorem pointed_old {L : List ℕ} {z : PeelState (ST1.representative x.1.1)}
    (ha : z.frame.active ∈ z.disk.boundary ∨ z.disk.filling.1 = 0)
    (h : OldBoundary L z.disk) : OldBoundary L z.pointedDisk := by
  rcases ha with ha | ha
  · obtain ⟨E, r, h1, h2, -⟩ := rerooted_active z.disk ha
    have h1' : z.pointedDisk = atRoot z.disk E r := h1
    rw [h1']
    intro a hL
    exact (reroot_slot h2).1 (h (r a) hL)
  · intro a
    have h1 : z.pointedDisk.filling.1 = z.disk.filling.1 := by
      unfold PeelState.pointedDisk EmbeddedDisk.rerootAt; split_ifs <;> rfl
    have := P490.pos_of_dart a
    omega

/-- **A step after the stop detaches the same caller.** -/
theorem stopped_detached {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) {ev}
    (hev : ev ∈ callerTrace x (stopped c z)) :
    detachedCaller x (stopped c z) ev = detachedCaller x c ev := by
  have hk : P1232.Keep c.disk.boundary z.pointedDisk (stopped c z).disk :=
    ⟨pointed_old (state_active hc hz) (state_data hc hz).1, fun _ _ h => h⟩
  have h1 := (P1232.keep_caller hk hev).1
  have he : (stopped c z).eligible.filter (· ∈ ev.child.boundary) =
      c.eligible.filter (· ∈ ev.child.boundary) := by
    show (c.eligible.filter (· ∈ z.pointedDisk.boundary)).filter _ = _
    rw [List.filter_filter]
    refine List.filter_congr fun t ht => ?_
    by_cases hb : t ∈ ev.child.boundary
    · simp [hb, h1.2 t (hc.2.1 t ht) hb]
    · simp [hb]
  rcases ev with ⟨step, inst, C, Z⟩
  cases step with
  | face => rfl
  | bridge =>
    dsimp only at he
    simp only [detachedCaller, he]
    rfl

/-- What is to be shown of the entry, for one sample. -/
theorem stopped_all {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
    {z : PeelState (ST1.representative x.1.1)}
    (hz : P872.before (P872.start x c) (callerTrace x c) l = some z) :
    (c.target x ≠ none → (stopped c z).target x = c.target x) ∧
      (callerTrace x (stopped c z)).length = (callerTrace x c).length - l ∧
      ∀ (i : ℕ) (ev), (callerTrace x c)[l + i]? = some ev →
        (callerTrace x (stopped c z))[i]? = some ev ∧
          detachedCaller x (stopped c z) ev = detachedCaller x c ev := by
  refine ⟨fun h => ?_, by rw [stopped_tail hc hz, List.length_drop], fun i ev h => ?_⟩
  · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h
    rw [ht, stopped_keeps hc hz ht]
  · have h1 : (callerTrace x (stopped c z))[i]? = some ev := by
      rw [stopped_tail hc hz, List.getElem?_drop, h]
    exact ⟨h1, stopped_detached hc hz (List.mem_of_getElem? h1)⟩

end CriticalFK.P1579

open CriticalFK CriticalFK.I01 CriticalFK.P1579 in
/-- **Gap2 of P1163.** -/
theorem CriticalFK.P1579.Gap2_of : CriticalFK.P1163.Gap2 := by
  intro c x P m _ hw hr p hp e t hq d hd
  have hx : x.2.2.2 = false := by
    by_contra h
    exact hw (by unfold palmWeight; rw [ite_eq_right fun h' => h h'.1])
  have hc : P656.CallerValid d := (P1291.mosaic_good hx hd).1
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hp
  have hg := P1118.piece_get hj
  have hafter : p.after = mosaicState x e p.first := by rw [hg, hq]; rfl
  have hlast : p.last = p.first := by rw [hg, hq]; rfl
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (hr.1.2.1 p hp).2.2.1
  have hs : mosaicState x e p.first = some z := hafter ▸ hz
  have hb : P872.before (P872.start x.2.1 d) (callerTrace x.2.1 d) p.first = some z := by
    have h := hs
    simp only [mosaicState, hd, Option.bind_eq_bind, Option.bind_some] at h
    exact h
  have hd' : mosaicCaller x p.request.address = some d := by rw [hq]; exact hd
  by_cases h0 : p.last = 0 ∧ d.fresh = true
  · -- the caller starts here afresh: the entry is the caller
    have hf : p.first = 0 := hlast ▸ h0.1
    have hzd : z.disk = d.disk := by
      rw [hf] at hb
      simp only [P872.before, ite_true, Option.some.injEq] at hb
      rw [← hb]; rfl
    refine ⟨d, z, ?_, hs, by rw [hzd], by rw [hzd], by rw [hzd], rfl, rfl, fun _ => rfl,
      by rw [hf, Nat.sub_zero], fun k ev h => ?_⟩
    · simp [terminalEntry, MosaicPiece.terminalCell, hd', hz, h0]
    · rw [hf, Nat.zero_add] at h
      exact ⟨ev, h, rfl, rfl, fun _ _ => rfl⟩
  · obtain ⟨h1, h2, h3⟩ := stopped_all hc hb
    refine ⟨P1291.stopped d z, z, ?_, hs, ?_, reroot_volume _ _,
      reroot_boundary _ (state_active hc hb), rfl, rfl, h1, h2, fun k ev h => ?_⟩
    · have hcell : p.terminalCell = some z.pointedDisk := by
        simp [MosaicPiece.terminalCell, hd', hz, h0]
      simp only [terminalEntry, hd', hcell, Option.bind_eq_bind, Option.bind_some, ite_eq_right h0]
      rfl
    · show (z.disk.rerootAt _).filling.1 = _
      unfold EmbeddedDisk.rerootAt; split_ifs <;> rfl
    · obtain ⟨h4, h5⟩ := h3 k ev h
      exact ⟨ev, h4, rfl, rfl, fun _ _ => by rw [h5]⟩

#print axioms CriticalFK.P1579.Gap2_of
