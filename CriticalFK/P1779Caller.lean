import CriticalFK.P1779Step
import CriticalFK.P1343Keep

/-! P1779: the disk of the caller at the address `a` is separated from the marked flag by at most `a.length` loops; the loop which a
face step exposes. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1779
open I01 S03 P84 P490 P865 P872 P873

variable {x : PalmSample}

theorem cut_located (hx : x.2.2.2 = false) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    P659.Located pair.1 ∧ P659.Located pair.2 := by
  constructor
  · exact P1311.caller_located hx (A := []) (c := freshCaller x.2.1 pair.1 true) (by simp [finiteCaller, hp])
  · exact P1311.caller_located hx (A := [0]) (c := freshCaller x.2.1 pair.2 true) (by simp [finiteCaller, hp, descendCaller])

/-- Every loop but the marked one leaves the central ring joined. -/
theorem base_near {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {e : TutteSide (ST1.representative (markedLoop x).map) ≃ RingDart D E} (H : RingInOriginal (markedLoop x) w D E e)
    {A : P1335.Loop x} (hA : A ≠ P1335.center x) {a : DiskDart D ⊕ DiskDart E} (hu : ¬ ringCrossed D E (.inl a))
    (hb : ∃ i, ringBase w D E i = some (.inl a)) : Rch x A (e.symm (.inl a)) (.inl x.2.2) := by
  obtain ⟨i, hi⟩ := hb
  have h1 := P661.base_loop H hi
  cases hd : e.symm (.inl a) with
  | inl t =>
    refine absurd ((H.2.2.1 (e.symm (.inl a))).1 ⟨t, hd⟩) ?_
    rwa [e.apply_symm_apply]
  | inr q =>
    rw [hd] at h1
    have h2 : comp (Sp x) (triangleFlag (Sp x) q) = comp (Sp x) x.2.2 := h1
    exact (rch_next (x := x) (free_inr q)).trans (rch_loop h2 (by rw [h2]; exact hA.symm))

theorem cut_near (hx : x.2.2.2 = false) {pair} (hp : embeddedCut (markedLoop x) = some pair) :
    Near x pair.1 ∅ ∧ Near x pair.2 ∅ := by
  obtain ⟨l1, l2⟩ := cut_located hx hp
  unfold embeddedCut at hp
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
  obtain ⟨q, -, hp⟩ := hp
  split_ifs at hp with hex
  cases Option.some.inj hp
  refine ⟨near_of l1 fun A _ hA a ha => ?_, near_of l2 fun A _ hA a ha => ?_⟩
  · exact base_near hex.choose_spec hA (a := .inl a) (Slot.uncrossed ⟨0, ha⟩) (P661.blue_base _ _ _ ha)
  · exact base_near hex.choose_spec hA (a := .inr a) (Slot.uncrossed ⟨0, ha⟩) (P661.red_base _ _ _ ha)

/-- Through the states of one caller. -/
theorem state_near {n : S12.Address} {c} (hc : mosaicCaller x n = some c) (hl : P659.Located c.disk) {S : Finset (P1335.Loop x)}
    (hn : Near x c.disk S) (l : ℕ) : ∀ {z}, mosaicState x n l = some z → P659.Located z.disk ∧ Near x z.disk S := by
  induction l with
  | zero => intro z hz; rw [P874.requestState_zero hc] at hz; cases hz; exact ⟨hl, hn⟩
  | succ l ih =>
    intro w hw
    have hw' := hw
    rw [P874.requestState_eq hc] at hw'
    simp only [P874.stateAt, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hw'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hw'
    obtain ⟨z, hz, hpe, -⟩ := step_data hc he
    obtain ⟨h1, h2⟩ := ih hz
    exact ⟨(P659.event_located h1 hpe).2, (step_near h1 h2 hpe).1⟩

theorem caller_near (hx : x.2.2.2 = false) {n : S12.Address} {c} (hc : mosaicCaller x n = some c) :
    P659.Located c.disk ∧ ∃ S : Finset (P1335.Loop x), S.card ≤ n.length ∧ Near x c.disk S := by
  obtain ⟨pair, hp⟩ := cut_of hc
  obtain ⟨l1, l2⟩ := cut_located hx hp
  obtain ⟨n1, n2⟩ := cut_near hx hp
  have key : ∀ ρ, (∀ c, mosaicCaller x ρ = some c → P659.Located c.disk ∧ Near x c.disk ∅) → ∀ n, Under ρ n → ∀ c, mosaicCaller x n = some c →
      P659.Located c.disk ∧ ∃ S : Finset (P1335.Loop x), S.card ≤ n.length ∧ Near x c.disk S := by
    intro ρ h0 n h
    induction h with
    | refl => intro c hc; exact ⟨(h0 c hc).1, ∅, by simp, (h0 c hc).2⟩
    | @tail u v _ hv ih =>
      obtain ⟨s, rfl⟩ := hv
      intro d hd
      obtain ⟨c, l, e, hc, he, hde⟩ := child_step hd
      obtain ⟨h1, S, hS, h2⟩ := ih c hc
      obtain ⟨z, hz, hpe, -⟩ := step_data hc he
      obtain ⟨h3, h4⟩ := state_near hc h1 h2 l hz
      rw [hde, child_length]
      refine ⟨(P659.event_located h3 hpe).1, ?_⟩
      rcases (step_near h3 h4 hpe).2 with ⟨_, _, -, h⟩ | ⟨_, _, L, -, h⟩
      · exact ⟨S, by omega, h⟩
      · exact ⟨insert L S, (Finset.card_insert_le _ _).trans (by omega), h.child⟩
  rcases under_root n with h | h
  · refine key _ (fun c hc => ?_) n h c hc
    simp only [mosaicCaller, hp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at hc
    subst hc; exact ⟨l1, n1⟩
  · refine key _ (fun c hc => ?_) n h c hc
    simp only [mosaicCaller, hp, Option.bind_eq_bind, Option.bind_some, descendMosaicCaller, Option.some.injEq] at hc
    subst hc; exact ⟨l2, n2⟩

/-- Step number `i` of the caller at the address `a` exposes the loop `L`. -/
def RingAt (x : PalmSample) (a : S12.Address) (i : ℕ) (L : P1335.Loop x) : Prop :=
  ∃ z e s runs S, mosaicState x a i = some z ∧ (mosaicTrace x a)[i]? = some e ∧ e.step = .face s runs ∧ S.card ≤ a.length ∧
    Exposes x z e.child e.after.disk runs S L

theorem ring_exists (hx : x.2.2.2 = false) {a : S12.Address} {i : ℕ} {e s runs} (he : (mosaicTrace x a)[i]? = some e)
    (hs : e.step = .face s runs) : ∃ L, RingAt x a i L := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨h1, S, hS, h2⟩ := caller_near hx hc
  obtain ⟨z, hz, hpe, -⟩ := step_data hc he
  obtain ⟨h3, h4⟩ := state_near hc h1 h2 i hz
  rcases (step_near h3 h4 hpe).2 with ⟨s', j, h, -⟩ | ⟨s', runs', L, h, hL⟩
  · rw [hs] at h; cases h
  · exact ⟨L, z, e, s', runs', S, hz, he, h, hS, hL⟩

theorem RingAt.depth {a : S12.Address} {i : ℕ} {L} (h : RingAt x a i L) : P1335.depth x L ≤ a.length := by
  obtain ⟨z, e, s, runs, S, -, -, -, hS, hL⟩ := h
  refine (Finset.card_le_card fun A hA => ?_).trans hS
  obtain ⟨h1, h2, h3⟩ := (Finset.mem_filter.1 hA).2
  by_contra h4
  obtain ⟨t, ht⟩ := hL.ex
  exact h3 t ht (hL.joined A h4 h2 h1 t ht)

/-- The flags of the loop are taken off by the step and do not belong to the child. -/
theorem RingAt.mem {a : S12.Address} {i : ℕ} {L} (h : RingAt x a i L) {t} (ht : comp (Sp x) t = L) :
    (.inl t : TutteSide (Sp x)) ∈ At x a i ∧ ∀ e, (mosaicTrace x a)[i]? = some e → (.inl t : TutteSide (Sp x)) ∉ Set.range e.child.dart := by
  obtain ⟨z, e, s, runs, S, hz, he, -, -, hL⟩ := h
  obtain ⟨h1, h2, h3⟩ := hL.mem t ht
  exact ⟨⟨z, e, hz, he, h1, h3⟩, fun e' he' => by cases he.symm.trans he'; exact h2⟩

theorem RingAt.not_center {a : S12.Address} {i : ℕ} {L} (h : RingAt x a i L) : L ≠ P1335.center x := by
  intro hL
  have ht : comp (Sp x) x.2.2 = L := hL.symm
  obtain ⟨z, e, _, _, _, hz, he, -⟩ := id h
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨pair, hp⟩ := cut_of hc
  rcases in_roots hp hc (st_sub hc i (at_sub i (h.mem ht).1)) with ⟨d, hd⟩ | ⟨d, hd⟩
  · exact P1587.central_off (a := []) (c := freshCaller x.2.1 pair.1 true) (by simp [finiteCaller, hp]) (d := d) hd rfl
  · exact P1587.central_off (a := [0]) (c := freshCaller x.2.1 pair.2 true) (by simp [finiteCaller, hp, descendCaller]) (d := d) hd rfl

end CriticalFK.P1779
