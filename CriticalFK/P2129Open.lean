import CriticalFK.P2129Slice

/-! P2129: a triangle of a piece has its base used up by the same piece, or the label of the base stands on an output port (`used_or_open`). The labels at the slots are
those of the used up bases whose triangle lies outside (`slot_iff`). Hence `Held.openSlot` as repaired, and `Facts.beyond`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2129
open I01 S03 P1856 P2051 P872 P873 P2045 P2138
open P865 (Adm request_eq isRing)

section scene
variable {S : Scene}

/-- A terminal shows a disk whose darts are the ones it uses up. -/
theorem Num.term {k i n t} (H : Num S k i (.terminal n t)) (hF : S.Fit) : ∃ D : EmbeddedDisk S.map, (pc S i (.terminal n t)).terminalCell = some D ∧
    P1118.Fit D ∧ range D.dart = Cs S i (.terminal n t) := by
  have hV := (adm hF).valid i _ H.2
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  obtain ⟨D, hD⟩ : ∃ D, (pc S i (.terminal n t)).terminalCell = some D := by unfold MosaicPiece.terminalCell; rw [hz]; exact ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := P1118.terminal_darts H.get (request_eq _ _) hD
  refine ⟨D, hD, h1, h2.trans ?_⟩
  have h3 : mosaicState S.real.sample n (pc S i (.terminal n t)).first = some z := hz
  unfold MosaicPiece.ownedDarts
  rw [request_eq]
  simp only [hz, Option.map_some, Option.getD_some]
  ext d
  exact ⟨fun h => ⟨z, h3, h⟩, fun ⟨z', hz', h⟩ => by cases h3.symm.trans hz'; exact h⟩

theorem Num.slot_sweep {k i n t u} (H : Num S k i (.sweep n t u)) (y b v : ℕ) : Slot S k y b v ↔ (v,b) ∈ port S k false y := by
  unfold P2051.Slot; rw [H.req]

theorem Num.slot_term {k i n t} (H : Num S k i (.terminal n t)) {D} (hD : (pc S i (.terminal n t)).terminalCell = some D) (y b v : ℕ) :
    Slot S k y b v ↔ y = 0 ∧ D.boundary[b]? = some v := by
  unfold P2051.Slot; rw [H.req]
  refine and_congr_right fun _ => ⟨?_, fun h => ⟨_, D, H.piece, hD, h⟩⟩
  rintro ⟨p, D', h1, h2, h3⟩
  obtain rfl := Option.some.inj (H.piece.symm.trans h1)
  obtain rfl := Option.some.inj (hD.symm.trans h2)
  exact h3

/-- A slot belongs to a sweep or a terminal. -/
theorem num_of_slot {k y b v} (h : Slot S k y b v) : ∃ i r, Num S k i r ∧ ((∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) := by
  unfold P2051.Slot at h
  split at h
  · next e => obtain ⟨i, H⟩ := num_of_request e; exact ⟨i, _, H, .inl ⟨_, _, _, rfl⟩⟩
  · next e => obtain ⟨i, H⟩ := num_of_request e; exact ⟨i, _, H, .inr ⟨_, _, rfl⟩⟩
  · exact h.elim

theorem Swept.cons {k i n t u z w} (W : Swept S k i n (.sweep n t u) z w) {d} : d ∈ Cs S i (.sweep n t u) ↔ d ∈ range z.disk.dart ∧ d ∉ range w.disk.dart := by
  refine (between_iff W.alive.1.choose_spec W.lt.le W.len).trans (and_congr ?_ (not_congr ?_))
  · exact ⟨fun ⟨z', hz', h⟩ => by cases W.before.symm.trans hz'; exact h, fun h => ⟨z, W.before, h⟩⟩
  · exact ⟨fun ⟨z', hz', h⟩ => by cases W.after.symm.trans hz'; exact h, fun h => ⟨w, W.after, h⟩⟩

theorem Swept.anti {k i n r z w} (W : Swept S k i n r z w) : range w.disk.dart ⊆ range z.disk.dart :=
  (state_anti W.alive.1.choose_spec W.lt.le W.before W.after).2

/-- **The labels at the slots.** -/
theorem Num.slot_iff (hF : S.Fit) {k i r} (H : Num S k i r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) (t : Fl S) :
    (∃ y b, Slot S k y b (label S t)) ↔ bs S.map t ∈ Cs S i r ∧ .inl t ∉ Cs S i r := by
  rcases hr with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    have f1 := P1118.state_fit W.before
    have f2 := P1118.state_fit W.after
    simp only [H.slot_sweep]
    rw [W.slot, W.cons, W.cons]
    unfold label
    rw [bd_iff f1.exact f1.injective, bd_iff f2.exact f2.injective]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun h => h3 ⟨h, fun h => h2 (W.anti h)⟩⟩, fun h => h2 h.1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, fun h => h3 ⟨h, fun h' => h2 (base_mem f2.exact h')⟩⟩, fun h => h2 h.1⟩
  · obtain ⟨D, hD, f, hd⟩ := H.term hF
    simp only [H.slot_term hD]
    rw [← hd, ← bd_iff f.exact f.injective, List.mem_iff_getElem?]
    exact ⟨fun ⟨_, b, _, h⟩ => ⟨b, h⟩, fun ⟨b, h⟩ => ⟨0, b, rfl, h⟩⟩

theorem central_made {k i a b} (H : Num S k i (.central a b)) {t} (ht : Side (P1856.rawSides (pc S i (.central a b))) t) : ∃ y p, (label S t,p) ∈ port S k true y := by
  obtain ⟨φ, R⟩ := central_ringed S.real.sample
  have hp : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
  rw [side_perm (raw_perm (request_eq _ _)), hp, R.side_iff] at ht
  obtain ⟨j, c, rfl, h1⟩ := ht
  obtain ⟨p, h2⟩ := interface_iff.2 ⟨j, ⟨h1.1, h1.2, rfl⟩, R.label j c⟩
  have hout : (pc S i (.central a b)).outputs = [(centralPanel S.real.sample).interface (pc S i (.central a b)).outerStart (pc S i (.central a b)).outerStop true,
      (centralPanel S.real.sample).interface (pc S i (.central a b)).outerStart (pc S i (.central a b)).outerStop false] := by
    unfold MosaicPiece.outputs; rw [request_eq, hp]
  cases ho : (centralPanel S.real.sample).outerBase j <;> rw [ho] at h2
  · exact ⟨1, p, by rw [H.ports, ite_eq_left rfl, hout]; exact h2⟩
  · exact ⟨0, p, by rw [H.ports, ite_eq_left rfl, hout]; exact h2⟩

/-- **The base of a triangle of a piece is used up by the piece or stands on an output port.** -/
theorem Num.used_or_open (hF : S.Fit) {k i r} (H : Num S k i r) {t} (ht : Side (P1856.rawSides (pc S i r)) t) :
    bs S.map t ∈ Cs S i r ∨ ∃ y p, (label S t,p) ∈ port S k true y := by
  by_cases hc : ∃ a b, r = .central a b
  · obtain ⟨a, b, rfl⟩ := hc; exact .inr (central_made H ht)
  have hc' : ∀ a b, r ≠ .central a b := fun a b h => hc ⟨a, b, h⟩
  rcases H.real hF ht hc' with ⟨n, a, b, rfl⟩ | ⟨n, a, rfl⟩ | hr
  · obtain ⟨z, w, W⟩ := H.swept hF
    have f1 := P1118.state_fit W.before
    have f2 := P1118.state_fit W.after
    have h1 := W.cons.1 (H.side_cons hF hc' ht)
    refine or_iff_not_imp_left.2 fun h2 => W.made (v := label S t) ?_ ?_
    · refine (bd_iff f2.exact f2.injective).2 ⟨?_, h1.2⟩
      by_contra h3; exact h2 (W.cons.2 ⟨base_mem f1.exact h1.1, h3⟩)
    · exact fun h => ((bd_iff f1.exact f1.injective).1 h).2 h1.1
  · obtain ⟨D, hD, f, hd⟩ := H.term hF
    have h1 := H.side_cons hF hc' ht
    rw [← hd] at h1 ⊢
    exact .inl (base_mem f.exact h1)
  · obtain ⟨z, e, s, runs, φ, L⟩ := H.sliced hF hr
    exact or_iff_not_imp_left.2 fun h => L.made H hr ht h

theorem open_of {a y p t} (h : S.flag a = some t) (h' : (label S t,p) ∈ port S a.1 true y) : Op S t := ⟨a, y, p, h, t, h, h'⟩

/-- **The repaired `openSlot`.** -/
theorem held_open (hF : S.Fit) (Z : Set ℂ) (hZ : S.Covers Z) (k y b : ℕ) (t : Fl S) (hs : Slot S k y b (label S t)) (hk : ∃ (c : Spot) (u : Fl S), c.1 = k ∧ S.flag c = some u)
    (ht : (S.tile t ∩ IGBlueprint.pt '' Z).Nonempty) : ∃ a y' p, S.flag a = some t ∧ Open S a y' p := by
  obtain ⟨a, ha⟩ := seen hF hZ ht
  obtain ⟨i, r, H, hr⟩ := num_of_slot hs
  obtain ⟨i', r', H', h1⟩ := num_of_flag ha
  obtain ⟨h2, h3⟩ := (H.slot_iff hF hr t).1 ⟨y, b, hs⟩
  obtain ⟨c, u, hc, hu⟩ := hk
  have h4 := (H.place u).1 ⟨c, hc, hu⟩
  rcases H'.used_or_open hF h1 with h5 | ⟨y', p, h5⟩
  · exfalso
    have hne : k ≠ a.1 := by
      rintro rfl
      obtain rfl : i = i' := Option.some.inj (H.1.symm.trans H'.1)
      obtain rfl : r = r' := Option.some.inj (H.2.symm.trans H'.2)
      refine h3 (H.side_cons hF ?_ h1)
      rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ <;> simp
    have h6 := (cons_meet hF H H' hne h4 h1 h2 h5).1
    rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩ <;> simp [isRing] at h6
  · exact ⟨a, y', p, ha, t, ha, h5⟩

theorem opp_bs (t : Fl S) : bs S.map (opp S t) = tutteFlip S.map (bs S.map t) := (P70.tutteFlip_triangleOf S.map t).symm

/-- **`Facts.beyond`.** -/
theorem beyond (hF : S.Fit) (t : Fl S) (k y b : ℕ) (c : Spot) (hs : Slot S k y b (label S t)) (hc : S.flag c = some (opp S t)) :
    (∃ c' : Spot, c'.1 = k ∧ S.flag c' = S.flag c) ∨ ∃ y' b', Slot S k y' b' (label S (opp S t)) := by
  obtain ⟨i, r, H, hr⟩ := num_of_slot hs
  obtain ⟨h2, h3⟩ := (H.slot_iff hF hr t).1 ⟨y, b, hs⟩
  have h4 : bs S.map (opp S t) ∈ Cs S i r := by rw [opp_bs]; exact cons_flip.2 h2
  by_cases h5 : .inl (opp S t) ∈ Cs S i r
  · obtain ⟨c', h6, h7⟩ := (H.place _).2 (H.cons_side hF hr h5)
    exact .inl ⟨c', h6, h7.trans hc.symm⟩
  · exact .inr ((H.slot_iff hF hr _).2 ⟨h4, h5⟩)
end scene
end CriticalFK.P2129
