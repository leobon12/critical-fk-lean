import CriticalFK.P1291Resume

/-! P1291: the caller which enters a stopped survivor runs through the remaining steps. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 S48 P656

variable {k : ℕ} {x : FiniteSample k}

/-- The survivor of a step consists of sides of the old disk, and the active one is gone. -/
theorem event_range {z : PeelState (ST1.representative x.1.1)} {a} (h : IsPeelEvent x z a) :
    (∀ d, ∃ d', a.after.disk.dart d = z.disk.dart d') ∧
      ∀ d, sideNumber (a.after.disk.dart d) ≠ z.frame.active := by
  obtain ⟨hz, -, -, -, h⟩ := h
  rcases a with ⟨s, ins, C, E⟩
  have key : ∀ {u v : DiskDart z.disk.filling.2}, sideNumber (z.disk.dart v) = z.frame.active →
      sideNumber (z.disk.dart u) = z.frame.active → u = v := fun h1 h2 =>
    hz.1 (sideNumber_injective (h2.trans h1.symm))
  rcases s with ⟨s, j⟩ | ⟨s, runs⟩ <;> cases ins <;> try contradiction
  · obtain ⟨-, -, -, hB, -⟩ := h
    cases s
    · obtain ⟨e, hm, -, hE, -⟩ := hB
      refine ⟨fun d => ⟨_, hE d⟩, fun d hd => ?_⟩
      dsimp only at hd
      rw [hE] at hd
      simpa using e.injective (key hm.2.2.2 hd)
    · obtain ⟨e, hm, hE, -⟩ := hB
      refine ⟨fun d => ⟨_, hE d⟩, fun d hd => ?_⟩
      dsimp only at hd
      rw [hE] at hd
      simpa using e.injective (key hm.2.2.2 hd)
  · obtain ⟨-, -, hF, -⟩ := h
    obtain ⟨-, -, -, e, hm, -, hE, -⟩ := hF
    refine ⟨fun d => ⟨_, hE d⟩, fun d hd => ?_⟩
    dsimp only at hd
    rw [hE] at hd
    simpa using e.injective (key hm.2.2.2 hd)

/-- What is known of every later state. -/
theorem trace_state (fuel : ℕ) : ∀ (z : PeelState (ST1.representative x.1.1)) (l : ℕ) (a),
    (peelTrace x fuel z)[l]? = some a → a.after.Valid ∧ a.after.frame.target = z.frame.target ∧
      (∀ d, ∃ d', a.after.disk.dart d = z.disk.dart d') ∧
      (∀ d, sideNumber (a.after.disk.dart d) ≠ z.frame.active) ∧
      (peelTrace x fuel z).drop (l + 1) = peelTrace x (fuel - (l + 1)) a.after ∧
      (Fintype.card (DiskDart z.disk.filling.2) < fuel →
        Fintype.card (DiskDart a.after.disk.filling.2) < fuel - (l + 1)) := by
  induction fuel with
  | zero => intro z l a h; simp [peelTrace] at h
  | succ fuel ih =>
    intro z l a h
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn] at h
    | some b =>
      have hb := nextPeel_some hn
      obtain ⟨r1, r2⟩ := event_range hb
      have hs := event_smaller hb
      simp only [peelTrace, hn] at h ⊢
      cases l with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h
        subst h
        exact ⟨hb.2.1, applySlot_target hb.2.2.1, r1, r2, by simp, fun h => by omega⟩
      | succ l =>
        rw [List.getElem?_cons_succ] at h
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih b.after l a h
        have r3 : ∀ d, ∃ d', a.after.disk.dart d = b.after.disk.dart d' := h3
        refine ⟨h1, h2.trans (applySlot_target hb.2.2.1), fun d => ?_, fun d => ?_, ?_, fun h => ?_⟩
        · obtain ⟨d', hd⟩ := h3 d
          obtain ⟨d'', hd'⟩ := r1 d'
          exact ⟨d'', hd.trans hd'⟩
        · obtain ⟨d', hd⟩ := h3 d
          rw [hd]; exact r2 d'
        · rw [List.drop_succ_cons, h5, Nat.succ_sub_succ]
        · have := h6 (by omega); omega

/-- Enough fuel is enough. -/
theorem trace_fuel (f : ℕ) : ∀ (g : ℕ) (z : PeelState (ST1.representative x.1.1)),
    Fintype.card (DiskDart z.disk.filling.2) < f → Fintype.card (DiskDart z.disk.filling.2) < g →
    peelTrace x f z = peelTrace x g z := by
  induction f with
  | zero => intro g z h; omega
  | succ f ih =>
    intro g z h h'
    obtain ⟨g, rfl⟩ : ∃ n, g = n + 1 := ⟨g - 1, by omega⟩
    cases hn : nextPeel x z with
    | none => simp [peelTrace, hn]
    | some b =>
      have := event_smaller (nextPeel_some hn)
      simp only [peelTrace, hn]
      rw [ih g b.after (by omega) (by omega)]

/-- The entry of a stopped caller. -/
def stopped (c : FanCaller (ST1.representative x.1.1)) (z : PeelState (ST1.representative x.1.1)) :
    FanCaller (ST1.representative x.1.1) :=
  ⟨z.pointedDisk, c.poolKey, c.originalRim, c.eligible.filter (· ∈ z.pointedDisk.boundary), 0, false, false⟩

theorem boundary_dart {D : EmbeddedDisk (ST1.representative x.1.1)} {v : ℕ} (h : v ∈ D.boundary) :
    ∃ d, sideNumber (D.dart d) = v := by
  unfold EmbeddedDisk.boundary at h
  obtain ⟨i, -, h⟩ := List.mem_filterMap.1 h
  obtain ⟨d, -, h⟩ := Option.map_eq_some_iff.1 h
  exact ⟨d, h⟩

/-- First hits agree for two tests which agree on the list up to the first hit. -/
theorem find_eq {p q : ℕ → Prop} [DecidablePred p] [DecidablePred q] (hp : ∃ j, p j) (hq : ∃ j, q j) (h1 : q (Nat.find hp))
    (h2 : ∀ j, q j → p j) : Nat.find hq = Nat.find hp :=
  le_antisymm (Nat.find_min' _ h1) (Nat.find_min' _ (h2 _ (Nat.find_spec hq)))

section
variable {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c) {l : ℕ}
  {z : PeelState (ST1.representative x.1.1)}
  (hz : P872.before (P872.start x c) (callerTrace x c) l = some z)
include hc hz

/-- A stopped caller without target stays without target; with a target it keeps it. -/
theorem stopped_target {t : ℕ} (hd : (stopped c z).target x = some t) :
    c.target x = some t ∧ z.Valid ∧ z.frame.target = t ∧ z.frame.active ≠ t := by
  obtain ⟨d1, d2⟩ := target_spec hd
  have d3 : t ∈ c.eligible ∧ t ∈ z.pointedDisk.boundary := by
    have := List.mem_filter.1 (show t ∈ c.eligible.filter (· ∈ z.pointedDisk.boundary) from d1)
    exact ⟨this.1, of_decide_eq_true this.2⟩
  have hact : (stopped c z).active = z.pointedDisk.boundary[0]?.getD 0 := rfl
  -- the pool list hits an eligible slot
  have hhit : ∃ j, c.targetAt x j = some t := by
    unfold FanCaller.target at hd
    split_ifs at hd with h
    exact ⟨_, hd⟩
  cases hct : c.target x with
  | none =>
    exfalso
    have htr : callerTrace x c = [] := by simp [callerTrace, hct]
    have hz0 : z = P872.start x c := by
      unfold P872.before at hz
      split_ifs at hz with h0
      · exact (Option.some.inj hz).symm
      · simp [htr] at hz
    have hall : ∀ j u, c.targetAt x j = some u → u ∈ c.eligible → u = c.active := by
      intro j u h1 h2
      by_contra h3
      unfold FanCaller.target at hct
      rw [dite_eq_left ⟨j, u, h1, h2, h3⟩] at hct
      obtain ⟨v, hv, -⟩ := Nat.find_spec (⟨j, u, h1, h2, h3⟩ :
        ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active)
      rw [hv] at hct; cases hct
    obtain ⟨j, hj⟩ := hhit
    have ht := hall j t hj d3.1
    have hp : 0 < c.disk.filling.1 := by
      rw [← boundary_length]; exact List.length_pos_of_mem (hc.2.1 t d3.1)
    have hs : c.sourceIndex < c.disk.boundary.length := by
      rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
    -- source and target coincide: the disk keeps its root or is rooted at the active slot
    have ha : z.frame.active = c.active := by
      rw [hz0]; exact frameAt_active _ hs
    have hm : z.frame.active ∈ z.disk.boundary := by
      rw [ha, ← ht, hz0]; exact hc.2.1 t d3.1
    have hzero : z.pointedDisk.boundary[0]? = some z.frame.active := by
      obtain ⟨E, r, h1, -, h3⟩ := rerooted_active z.disk hm
      exact (congrArg (fun D : EmbeddedDisk _ => D.boundary[0]?) h1).trans h3
    apply d2
    rw [hact, hzero, Option.getD_some, ha, ht]
  | some t₀ =>
    have hv0 : (P872.start x c).Valid := by
      have := caller_initial hc hct
      simpa [P872.start, hct] using this
    have hs2 := target_perimeter hc (by simp [hct])
    have hs : c.sourceIndex < c.disk.boundary.length := by
      rw [boundary_length]; exact hc.2.2.resolve_right (by omega)
    have hm0 := hc.2.1 _ (target_spec hct).1
    have a0 : (P872.start x c).frame.active = c.active := frameAt_active _ hs
    have t0 : (P872.start x c).frame.target = t₀ := by
      show (frameAt _ _ (c.disk.boundary.idxOf ((c.target x).getD c.active))).target = _
      rw [hct, Option.getD_some, frameAt_target _ (List.idxOf_lt_length_iff.2 hm0),
        List.getElem?_idxOf hm0, Option.getD_some]
    have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) (P872.start x c) := by
      simp [callerTrace, hct, routeTrace, P872.start]
    have key : z.Valid ∧ z.frame.target = t₀ ∧
        (z.frame.active = c.active ∨ ∀ d, sideNumber (z.disk.dart d) ≠ c.active) := by
      unfold P872.before at hz
      split_ifs at hz with h0
      · obtain rfl := Option.some.inj hz
        exact ⟨hv0, t0, .inl a0⟩
      · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
        rw [htr] at ha
        obtain ⟨h1, h2, -, h4, -⟩ := trace_state _ _ _ _ ha
        exact ⟨h1, h2.trans t0, .inr (a0 ▸ h4)⟩
    obtain ⟨hv, ht, hsrc⟩ := key
    obtain ⟨E, r, hE, hr⟩ := pointed_root hv
    have hrim : z.pointedDisk.boundary = frameRim z.frame := by rw [hE]; exact hr.rim hv
    have hda : (stopped c z).active = z.frame.active := by rw [hact, hrim]; rfl
    have hnd : z.frame.active ≠ z.frame.target := by
      have := hv.2.1
      unfold SlotFrame.Valid SlotFrame.slots at this
      intro he
      rw [he] at this
      simp at this
    have hmem : t₀ ∈ z.pointedDisk.boundary := by rw [hrim, ← ht]; simp [frameRim]
    have same : ∀ j, (stopped c z).targetAt x j = c.targetAt x j := fun _ => rfl
    have hct' := hct
    unfold FanCaller.target at hct' hd
    split_ifs at hct' hd with h1 h2
    have hf : Nat.find h2 = Nat.find h1 := by
      refine find_eq h1 h2 ?_ ?_
      · refine ⟨t₀, hct', ?_, ?_⟩
        · exact List.mem_filter.2 ⟨(target_spec hct).1, decide_eq_true hmem⟩
        · rw [hda, ← ht]; exact hnd.symm
      · rintro j ⟨u, u1, u2, u3⟩
        have u4 := List.mem_filter.1 (show u ∈ c.eligible.filter (· ∈ z.pointedDisk.boundary) from u2)
        have u5 : u ∈ z.pointedDisk.boundary := of_decide_eq_true u4.2
        refine ⟨u, u1, u4.1, fun he => ?_⟩
        rcases hsrc with h | h
        · exact u3 (by rw [hda, h, he])
        · rw [hE] at u5
          obtain ⟨d, hd⟩ := boundary_dart u5
          exact h (r d) (hd.trans he)
    rw [hf] at hd
    have : t = t₀ := Option.some.inj (hd.symm.trans hct')
    subst this
    exact ⟨rfl, hv, ht, ht ▸ hnd⟩

/-- **The entry of a stopped caller makes the remaining steps.** -/
theorem stopped_trace {t : ℕ} (hd : (stopped c z).target x = some t) :
    callerTrace x (stopped c z) = (callerTrace x c).drop l ∧
      callerSplit x (stopped c z) = z.frame.lengths := by
  obtain ⟨hct, hv, ht, hne⟩ := stopped_target hc hz hd
  obtain ⟨E, r, hE, hr⟩ := pointed_root hv
  have hrim : z.pointedDisk.boundary = frameRim z.frame := by rw [hE]; exact hr.rim hv
  have hnd : (frameRim z.frame).Nodup := by
    rw [← frameRim_rotate, List.nodup_rotate, List.nodup_reverse]; exact hv.2.1
  have hidx : (frameRim z.frame).idxOf t = z.frame.left.length + 1 := by
    have h1 : (frameRim z.frame)[z.frame.left.length + 1]? = some t := by
      simp [frameRim, ht]
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
    rw [← h3]; exact hnd.idxOf_getElem _ h2
  have hframe : frameAt z.pointedDisk.boundary 0 (z.pointedDisk.boundary.idxOf t) = z.frame := by
    rw [hrim, hidx, frameAt_frameRim]
  have hstart : callerTrace x (stopped c z) = peelTrace x (6 * (k + 1) + 1) z := by
    simp only [callerTrace, hd, routeTrace]
    show peelTrace x _ ⟨z.pointedDisk, frameAt z.pointedDisk.boundary 0
      (z.pointedDisk.boundary.idxOf t)⟩ = _
    rw [hframe, hE]
    exact rooted_trace hv hr _
  refine ⟨?_, ?_⟩
  · have htr : callerTrace x c = peelTrace x (6 * (k + 1) + 1) (P872.start x c) := by
      simp [callerTrace, hct, routeTrace, P872.start]
    have hcard : ∀ D : EmbeddedDisk (ST1.representative x.1.1), Function.Injective D.dart →
        Fintype.card (DiskDart D.filling.2) < 6 * (k + 1) + 1 := fun D hD => by
      have hh := Fintype.card_le_of_injective D.dart hD
      rw [P70.tutteSide_card] at hh
      exact Nat.lt_succ_of_le hh
    rw [hstart, htr]
    unfold P872.before at hz
    split_ifs at hz with h0
    · obtain rfl := Option.some.inj hz
      rw [h0, List.drop_zero]
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
      rw [htr] at ha
      obtain ⟨-, -, -, -, h5, h6⟩ := trace_state _ _ _ _ ha
      rw [show l - 1 + 1 = l by omega] at h5 h6
      rw [h5]
      exact trace_fuel _ _ _ (hcard _ hv.1) (h6 (hcard _ hc.1))
  · unfold callerSplit
    rw [hd, Option.getD_some]
    exact congrArg SlotFrame.lengths hframe

theorem stopped_sides {t : ℕ} (hd : (stopped c z).target x = some t) (n : ℕ) :
    P661.callerSides x (stopped c z) n = P661.callerSides x c (l + n) := by
  obtain ⟨h1, h2⟩ := stopped_trace hc hz hd
  obtain ⟨hct, -⟩ := stopped_target hc hz hd
  have hl : (callerSplit x c :: (callerTrace x c).map (·.after.frame.lengths))[l]? =
      some z.frame.lengths := by
    unfold P872.before at hz
    split_ifs at hz with h0
    · obtain rfl := Option.some.inj hz
      rw [h0]; rfl
    · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 hz
      obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
      rw [List.getElem?_cons_succ, List.getElem?_map]
      simp only [Nat.add_sub_cancel] at ha
      rw [ha]; rfl
  obtain ⟨hl1, hl2⟩ := List.getElem?_eq_some_iff.1 hl
  have hlist : callerSplit x (stopped c z) ::
      (callerTrace x (stopped c z)).map (·.after.frame.lengths) =
      (callerSplit x c :: (callerTrace x c).map (·.after.frame.lengths)).drop l := by
    rw [h1, h2, ← hl2, List.map_drop]
    exact List.cons_getElem_drop_succ (h := hl1)
  unfold P661.callerSides
  dsimp only
  rw [hlist, List.length_drop, List.getElem?_drop]
  set L := callerSplit x c :: (callerTrace x c).map (·.after.frame.lengths)
  rw [show l + min n (L.length - l - 1) = min (l + n) (L.length - 1) by omega,
    List.getElem?_eq_getElem (by omega)]
  rfl
end

end CriticalFK.P1291
