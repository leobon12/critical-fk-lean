import CriticalFK.P2128Step

/-! P2128: many steps with the same words. `Way`: two runs of states joined by `Adv`. `Way.res`: the lists of sides show the same picture, a known pair (slot of the first state or base of a flag)
stands at the same places of the last rim, and what lies across a known base is known, unless it is still on the last rim. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

section one
variable {n : ℕ+} {M : ST1.Decorated n}

structure Good (z : PeelState M) : Prop where
  loc : Located z.disk
  valid : z.Valid

theorem Good.dart {z : PeelState M} (_ : Good z) {v} (h : v ∈ z.disk.boundary) : ∃ a, Slot z.disk.filling.2 a ∧ lb (z.disk.dart a) = v := P1312.mem_boundary.1 h

theorem Good.stk_mem {z : PeelState M} (H : Good z) {s : F14.Side} {i v : ℕ} (h : (stk z.frame s)[i]? = some v) : v ∈ z.disk.boundary := by
  rw [← P866.slots_boundary H.valid]
  have h1 := List.mem_of_getElem? h
  unfold stk at h1
  unfold SlotFrame.slots
  rcases List.mem_cons.1 h1 with rfl | h1
  · simp
  · have h2 := List.mem_reverse.1 h1
    cases s <;> simp only [SlotFrame.sideList] at h2 <;> simp [h2]

theorem Good.range {z : PeelState M} (H : Good z) {d : TutteSide M} (h : lb d ∈ z.disk.boundary) : d ∈ range z.disk.dart := by
  obtain ⟨a, -, ha⟩ := H.dart h
  exact ⟨a, lb_inj ha⟩

/-- A label stands at one position, except the active one, which stands on both sides. -/
theorem Good.pos_one {z : PeelState M} (H : Good z) {s t : F14.Side} {i j v : ℕ} (h : (stk z.frame s)[i]? = some v) (h' : (stk z.frame t)[j]? = some v) : (t = s ∧ j = i) ∨ (i = 0 ∧ j = 0) := by
  have hn : z.frame.slots.Nodup := H.valid.2.1
  unfold SlotFrame.slots at hn
  simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_singleton, List.mem_reverse, List.nodup_reverse] at hn
  obtain ⟨-, ⟨nl, -, hla⟩, nr, hr⟩ := hn
  have nd (s : F14.Side) : (z.frame.sideList s).Nodup := by cases s; exacts [nl, nr]
  have na (s : F14.Side) : z.frame.active ∉ z.frame.sideList s := by
    cases s
    · exact fun h => hla _ h _ rfl rfl
    · exact fun h => hr _ (.inr rfl) _ h rfl
  cases i with
  | zero =>
    cases j with
    | zero => exact .inr ⟨rfl, rfl⟩
    | succ j =>
      rw [stk_zero] at h
      rw [stk_succ, ← h] at h'
      exact absurd (List.mem_reverse.1 (List.mem_of_getElem? h')) (na t)
  | succ i =>
    cases j with
    | zero =>
      rw [stk_zero] at h'
      rw [stk_succ, ← h'] at h
      exact absurd (List.mem_reverse.1 (List.mem_of_getElem? h)) (na s)
    | succ j =>
      rw [stk_succ] at h h'
      have m1 := List.mem_reverse.1 (List.mem_of_getElem? h)
      have m2 := List.mem_reverse.1 (List.mem_of_getElem? h')
      have e : t = s := by
        cases s <;> cases t
        · rfl
        · exact absurd rfl (hr _ (.inl m1) _ m2)
        · exact absurd rfl (hr _ (.inl m2) _ m1)
        · rfl
      subst e
      have : i = j := ((List.nodup_reverse.2 (nd t)).getElem?_inj (List.getElem?_eq_some_iff.1 h).1).1 (h.trans h'.symm)
      exact .inl ⟨rfl, by rw [this]⟩
end one

section two
variable {n m : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated m}

/-- Known pairs: slots at the same position, or bases of flags at the same place. -/
def Kn (z : PeelState M) (z' : PeelState M') (l : List (TutteSide M)) (l' : List (TutteSide M')) (d : TutteSide M) (d' : TutteSide M') : Prop := Pos z z' d d' ∨ Bs l l' d d'

theorem kn_inj {z : PeelState M} {z' : PeelState M'} (H : Good z) (H' : Good z') {l l'} (P : Pair l l') (h : ∀ t ∈ Fg l, .inl t ∈ range z.disk.dart)
    (h' : ∀ t ∈ Fg l', .inl t ∈ range z'.disk.dart) {d d' c c'} (h1 : Kn z z' l l' d d') (h2 : Kn z z' l l' c c') : d = c ↔ d' = c' := by
  have off {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (H : Good z) {l : List (TutteSide M)} (h : ∀ t ∈ Fg l, .inl t ∈ range z.disk.dart) {s : F14.Side} {i : ℕ} {t}
      (h1 : (stk z.frame s)[i]? = some (lb (bs M t))) (ht : t ∈ Fg l) : False := by
    obtain ⟨a, ha, h2⟩ := H.dart (H.stk_mem h1)
    exact slot_off H.loc H.valid.1 ha (lb_inj h2) (h t ht)
  rcases h1 with ⟨s, i, a1, a2⟩ | ⟨t, t', a1, rfl, rfl⟩ <;> rcases h2 with ⟨r, j, b1, b2⟩ | ⟨u, u', b1, rfl, rfl⟩
  · constructor
    · rintro rfl
      rcases H.pos_one a1 b1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lb_inj (Option.some.inj (a2.symm.trans b2))
    · rintro rfl
      rcases H'.pos_one a2 b2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact lb_inj (Option.some.inj (a1.symm.trans b1))
  · exact iff_of_false (by rintro rfl; exact off H h a1 b1.left) (by rintro rfl; exact off H' h' a2 b1.right)
  · exact iff_of_false (by rintro rfl; exact off H h b1 a1.left) (by rintro rfl; exact off H' h' b2 a1.right)
  · exact P.base a1 b1

/-- Two runs with the same word. -/
inductive Way : PeelState M → PeelState M' → PeelState M → PeelState M' → List (TutteSide M) → List (TutteSide M') → Prop
  | stop {z z'} : Good z → Good z' → Way z z' z z' [] []
  | step {z z' z₁ z₁' w w' l l' L L'} : Good z → Good z' → range z₁.disk.dart ⊆ range z.disk.dart → range z₁'.disk.dart ⊆ range z'.disk.dart → z₁.frame.target = z.frame.target →
      Adv z z₁ z' z₁' l l' → Way z₁ z₁' w w' L L' → Way z z' w w' (l ++ L) (l' ++ L')

/-- What is known at the end. -/
structure Res (z : PeelState M) (z' : PeelState M') (w : PeelState M) (w' : PeelState M') (L : List (TutteSide M)) (L' : List (TutteSide M')) : Prop where
  good : Good z ∧ Good z' ∧ Good w ∧ Good w'
  aim : w.frame.target = z.frame.target
  pair : Pair L L'
  mate : ∀ t t', Tw L L' t t' → Tw L L' (nb M t) (nb M' t')
  sub : ∀ t ∈ Fg L, .inl t ∈ range z.disk.dart
  sub' : ∀ t ∈ Fg L', .inl t ∈ range z'.disk.dart
  anti : range w.disk.dart ⊆ range z.disk.dart
  anti' : range w'.disk.dart ⊆ range z'.disk.dart
  track : ∀ d d', Kn z z' L L' d d' → (∀ (y : F14.Side) (p : ℕ), (stk w.frame y)[p]? = some (lb d) ↔ (stk w'.frame y)[p]? = some (lb d')) ∧ (lb d ∈ w.disk.boundary ↔ lb d' ∈ w'.disk.boundary)
  turn : ∀ d d' c c', Kn z z' L L' d d' → Kn z z' L L' c c' → lb d ∉ w.disk.boundary ∨ lb c ∉ w.disk.boundary → (tutteFlip M d = c ↔ tutteFlip M' d' = c')
  dead : ∀ (s : F14.Side) (i : ℕ), (∃ v, (stk z.frame s)[i]? = some v ∧ v ∉ w.disk.boundary) ↔ ∃ v, (stk z'.frame s)[i]? = some v ∧ v ∉ w'.disk.boundary

/-- The slots which are used up, one step more. -/
theorem dead_step {z z₁ w : PeelState M} {z' z₁' w' : PeelState M'} (H' : Good z') (Hw' : Good w') (ha : range w'.disk.dart ⊆ range z₁'.disk.dart) {s : F14.Side} {h : ℕ} {R R' : List ℕ}
    (hR : R.length = R'.length) (h1 : stk z₁.frame s = R ++ (stk z.frame s).drop h) (h1' : stk z₁'.frame s = R' ++ (stk z'.frame s).drop h)
    (hh : h ≤ (stk z'.frame s).length) (gone : ∀ (i : ℕ), i < h → ∀ d, (stk z'.frame s)[i]? = some (lb d) → d ∉ range z₁'.disk.dart)
    (ih : ∀ (i : ℕ), (∃ v, (stk z₁.frame s)[i]? = some v ∧ v ∉ w.disk.boundary) → ∃ v, (stk z₁'.frame s)[i]? = some v ∧ v ∉ w'.disk.boundary) (i : ℕ)
    (hv : ∃ v, (stk z.frame s)[i]? = some v ∧ v ∉ w.disk.boundary) : ∃ v, (stk z'.frame s)[i]? = some v ∧ v ∉ w'.disk.boundary := by
  rcases Nat.lt_or_ge i h with hi | hi
  · have h2 := List.getElem?_eq_getElem (hi.trans_le hh)
    obtain ⟨a, -, h3⟩ := H'.dart (H'.stk_mem h2)
    refine ⟨_, h2, fun h4 => gone i hi (z'.disk.dart a) (by rw [h2, ← h3]) (ha (Hw'.range ?_))⟩
    rw [h3]; exact h4
  · obtain ⟨v, hv, hv'⟩ := hv
    obtain ⟨u, h2, h3⟩ := ih (R.length + (i - h)) ⟨v, by rw [h1, List.getElem?_append_right (by omega), List.getElem?_drop, show h + (R.length + (i-h) - R.length) = i by omega, hv], hv'⟩
    refine ⟨u, ?_, h3⟩
    rwa [h1', List.getElem?_append_right (by omega), List.getElem?_drop, show h + (R.length + (i-h) - R'.length) = i by omega] at h2

theorem flip_iff {n : ℕ+} {M : ST1.Decorated n} {d c : TutteSide M} : tutteFlip M d = c ↔ d = tutteFlip M c :=
  ⟨fun h => by rw [← h, P70.tutteFlip_involutive], fun h => by rw [h, P70.tutteFlip_involutive]⟩

theorem Way.res {z z' w w'} {L : List (TutteSide M)} {L' : List (TutteSide M')} (W : Way z z' w w' L L') : Res z z' w w' L L' := by
  induction W with
  | @stop z z' H H' =>
    have e1 : ∀ t, t ∉ Fg ([] : List (TutteSide M)) := by rw [Fg_plain (by simp)]; simp
    have e2 : ∀ t, t ∉ Fg ([] : List (TutteSide M')) := by rw [Fg_plain (by simp)]; simp
    have kn {d d'} (h : Kn z z' [] [] d d') : Pos z z' d d' := h.resolve_right fun ⟨t, t', h, _⟩ => e1 t h.left
    refine ⟨⟨H, H', H, H'⟩, rfl, Pair.plain rfl (by simp) (by simp), fun t t' h => (e1 t h.left).elim, fun t h => (e1 t h).elim, fun t h => (e2 t h).elim, subset_rfl, subset_rfl, fun d d' h => ?_, fun d d' c c' h1 h2 h3 => ?_,
      fun s i => iff_of_false (fun ⟨v, h1, h2⟩ => h2 (H.stk_mem h1)) fun ⟨v, h1, h2⟩ => h2 (H'.stk_mem h1)⟩
    · obtain ⟨s, i, h1, h2⟩ := kn h
      refine ⟨fun y p => ⟨fun h3 => ?_, fun h3 => ?_⟩, iff_of_true (H.stk_mem h1) (H'.stk_mem h2)⟩
      · rcases H.pos_one h1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h2
        · exact h2
      · rcases H'.pos_one h2 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact h1
    · obtain ⟨s, i, g1, -⟩ := kn h1
      obtain ⟨r, j, g2, -⟩ := kn h2
      exact (h3.elim (· (H.stk_mem g1)) (· (H.stk_mem g2))).elim
  | @step z z' z₁ z₁' w w' l l' L L' H H' s1 s1' st A W ih =>
    obtain ⟨-, -, Hw, Hw'⟩ := ih.good
    have dis : Disjoint (Fg l) (Fg L) := disjoint_left.2 fun t h1 h2 => (A.sub t h1).2 (ih.sub t h2)
    have dis' : Disjoint (Fg l') (Fg L') := disjoint_left.2 fun t h1 h2 => (A.sub' t h1).2 (ih.sub' t h2)
    have P : Pair (l ++ L) (l' ++ L') := A.pair.append ih.pair dis dis'
    have sub : ∀ t ∈ Fg (l ++ L), .inl t ∈ range z.disk.dart := fun t h => by
      rw [Fg_append] at h; exact h.elim (fun h => (A.sub t h).1) fun h => s1 (ih.sub t h)
    have sub' : ∀ t ∈ Fg (l' ++ L'), .inl t ∈ range z'.disk.dart := fun t h => by
      rw [Fg_append] at h; exact h.elim (fun h => (A.sub' t h).1) fun h => s1' (ih.sub' t h)
    have back {d d'} (h : Pos z z' d d' ∨ Bs l l' d d') : Kn z z' (l ++ L) (l' ++ L') d d' :=
      h.imp id fun ⟨t, t', h, h'⟩ => ⟨t, t', (Tw_append A.pair.len).2 (.inl h), h'⟩
    -- a known pair goes on or is used up
    have go {d d'} (h : Kn z z' (l ++ L) (l' ++ L') d d') : Kn z₁ z₁' L L' d d' ∨
        d ∉ range z₁.disk.dart ∧ d' ∉ range z₁'.disk.dart ∧ Kn z z' (l ++ L) (l' ++ L') (tutteFlip M d) (tutteFlip M' d') := by
      have h1 : (Pos z z' d d' ∨ Bs l l' d d') ∨ Bs L L' d d' := by
        rcases h with h | ⟨t, t', h, h'⟩
        · exact .inl (.inl h)
        · rcases (Tw_append A.pair.len).1 h with h | h
          · exact .inl (.inr ⟨t, t', h, h'⟩)
          · exact .inr ⟨t, t', h, h'⟩
      rcases h1 with h1 | h1
      · exact (A.turn d d' h1).imp .inl fun ⟨a, b, c⟩ => ⟨a, b, back c⟩
      · exact .inl (.inr h1)
    refine ⟨⟨H, H', Hw, Hw'⟩, ih.aim.trans st, P, fun t t' h => (Tw_append A.pair.len).2 (((Tw_append A.pair.len).1 h).imp (A.mate t t') (ih.mate t t')), sub, sub', ih.anti.trans s1, ih.anti'.trans s1', fun d d' h => ?_, fun d d' c c' h1 h2 h3 => ?_, fun s i => ?_⟩
    · rcases go h with h | ⟨h1, h2, -⟩
      · exact ih.track d d' h
      · have k1 : lb d ∉ w.disk.boundary := fun h => h1 (ih.anti (Hw.range h))
        have k2 : lb d' ∉ w'.disk.boundary := fun h => h2 (ih.anti' (Hw'.range h))
        exact ⟨fun y p => iff_of_false (fun h => k1 (Hw.stk_mem h)) fun h => k2 (Hw'.stk_mem h), iff_of_false k1 k2⟩
    · rcases go h1 with g1 | ⟨-, -, g1⟩
      · rcases go h2 with g2 | ⟨-, -, g2⟩
        · exact ih.turn d d' c c' g1 g2 h3
        · rw [flip_iff, flip_iff]
          exact kn_inj H H' P sub sub' h1 g2
      · exact kn_inj H H' P sub sub' g1 h2
    · obtain ⟨h, R, R', hR, a1, a2, a3, a4, a5⟩ := A.shift s
      exact ⟨dead_step H' Hw' ih.anti' hR a1 a2 a4 (fun i hi => (a5 i hi).2) (fun i => (ih.dead s i).1) i,
        dead_step H Hw ih.anti hR.symm a2 a1 a3 (fun i hi => (a5 i hi).1) (fun i => (ih.dead s i).2) i⟩
end two
end CriticalFK.P2128
#print axioms CriticalFK.P2128.Way.res
