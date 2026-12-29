import CriticalFK.P2128Slots

/-! P2128: one step of two explorations with the same word. `Pos`: two slots at the same position, seen from the active one. `Bs`: the bases of two flags at the same place.
`Adv`: what one step does with these pairs: every slot of the next state is such a pair, and a pair either goes on to the next state, or it is used up and the other sides of its two edges are such a pair again. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P490 P656 P659 P2127 P872

section defs
variable {n m : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated m}

def Pos (z : PeelState M) (z' : PeelState M') (d : TutteSide M) (d' : TutteSide M') : Prop :=
  ∃ (s : F14.Side) (i : ℕ), (stk z.frame s)[i]? = some (lb d) ∧ (stk z'.frame s)[i]? = some (lb d')

def Bs (l : List (TutteSide M)) (l' : List (TutteSide M')) (d : TutteSide M) (d' : TutteSide M') : Prop := ∃ t t', Tw l l' t t' ∧ d = bs M t ∧ d' = bs M' t'

/-- The flag on the other side of the crossed side. -/
def nb (M : ST1.Decorated n) (t : ST1.Flag n) : ST1.Flag n := ST1.across M.1.val 1 t
theorem flip_inl (t : ST1.Flag n) : tutteFlip M (.inl t) = .inl (nb M t) := rfl

/-- What one step does. -/
structure Adv (z z₁ : PeelState M) (z' z₁' : PeelState M') (l : List (TutteSide M)) (l' : List (TutteSide M')) : Prop where
  pair : Pair l l'
  mate : ∀ t t', Tw l l' t t' → Tw l l' (nb M t) (nb M' t')
  sub : ∀ t ∈ Fg l, .inl t ∈ range z.disk.dart ∧ .inl t ∉ range z₁.disk.dart
  sub' : ∀ t ∈ Fg l', .inl t ∈ range z'.disk.dart ∧ .inl t ∉ range z₁'.disk.dart
  shift : ∀ s, ∃ (h : ℕ) (R R' : List ℕ), R.length = R'.length ∧ stk z₁.frame s = R ++ (stk z.frame s).drop h ∧ stk z₁'.frame s = R' ++ (stk z'.frame s).drop h ∧
    h ≤ (stk z.frame s).length ∧ h ≤ (stk z'.frame s).length ∧ ∀ i < h, (∀ d, (stk z.frame s)[i]? = some (lb d) → d ∉ range z₁.disk.dart) ∧
      ∀ d, (stk z'.frame s)[i]? = some (lb d) → d ∉ range z₁'.disk.dart
  new : ∀ d d', Pos z₁ z₁' d d' → Pos z z' d d' ∨ Bs l l' d d'
  turn : ∀ d d', Pos z z' d d' ∨ Bs l l' d d' → Pos z₁ z₁' d d' ∨
    d ∉ range z₁.disk.dart ∧ d' ∉ range z₁'.disk.dart ∧ (Pos z z' (tutteFlip M d) (tutteFlip M' d') ∨ Bs l l' (tutteFlip M d) (tutteFlip M' d'))

/-- Two drawings of one disk. -/
structure Child (D : EmbeddedDisk M) (D' : EmbeddedDisk M') (φ : DiskDart D.filling.2 → DiskDart D'.filling.2) : Prop where
  fill : D.filling = D'.filling
  pair : Pair D.sides D'.sides
  mate : ∀ t t', Tw D.sides D'.sides t t' → Tw D.sides D'.sides (nb M t) (nb M' t')
  flip : ∀ a, φ (diskFlip D.filling.2 a) = diskFlip D'.filling.2 (φ a)
  rim : ∀ i a, boundaryDart D.filling.2 i = some a → boundaryDart D'.filling.2 i = some (φ a)
  of : ∀ t t', Tw D.sides D'.sides t t' → ∃ a, ¬ diskCrossed D.filling.2 a ∧ D.dart a = bs M t ∧ D'.dart (φ a) = bs M' t'
  known : ∀ a, ¬ Slot D.filling.2 a → ¬ diskCrossed D.filling.2 a → Bs D.sides D'.sides (D.dart a) (D'.dart (φ a))

theorem child_of {D : EmbeddedDisk M} {D' : EmbeddedDisk M'} (h : Located D) (h' : Located D') (hi : Function.Injective D.dart) (hi' : Function.Injective D'.dart)
    (hf : D.filling = D'.filling) (hb : D.blue = D'.blue) : ∃ φ, Child D D' φ := by
  obtain ⟨F, d, u, b⟩ := D
  obtain ⟨F', d', u', b'⟩ := D'
  dsimp only at hf hb
  subst hf hb
  refine ⟨id, rfl, pair_disk h h' hi hi', fun t t' ht => ?_, fun _ => rfl, fun _ _ h => h, fun t t' ht => ?_, fun a h1 h2 => ?_⟩
  · obtain ⟨c, h1, h2⟩ := tw_dart h h' ht
    exact tw_disk (a := diskFlip F.2 c) ((h.flip c).trans (by dsimp only; rw [h1]; rfl)) ((h'.flip c).trans (by dsimp only; rw [h2]; rfl))
  · obtain ⟨c, h1, h2⟩ := tw_dart h h' ht
    exact ⟨base F c, base_plain h h1, (around h h1).2, (around h' h2).2⟩
  · obtain ⟨c, h3, rfl⟩ := base_of h1 h2
    obtain ⟨t, ht⟩ := (h.cross c).1 h3
    obtain ⟨t', ht'⟩ := (h'.cross c).1 h3
    exact ⟨t, t', tw_disk ht ht', (around h ht).2, (around h' ht').2⟩
end defs

section one
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

theorem exact_of {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) : Exact D :=
  ⟨h.flip, h.cross, fun a ha => h.next a fun hs => hs.uncrossed ha⟩

/-- A state with its next step. -/
structure Go (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) : Prop where
  loc : Located z.disk
  ev : IsPeelEvent x z e

theorem Go.split (H : Go x z e) : P874.Split z e.child e.after.disk (exposedOperation x z e) := P874.event_split (exact_of H.loc).good H.ev
theorem Go.child (H : Go x z e) : Located e.child := (event_located H.loc H.ev).1
theorem Go.after (H : Go x z e) : Located e.after.disk := (event_located H.loc H.ev).2
theorem Go.child_inj (H : Go x z e) : Function.Injective e.child.dart := by
  obtain ⟨⟨f, hf, he⟩, -⟩ := event_sub H.ev
  exact fun a b h => hf.inj (H.ev.1.1 (by rw [← he, ← he]; exact h))

theorem range_flip {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Placed D) {d} : tutteFlip M d ∈ range D.dart ↔ d ∈ range D.dart := by
  have key : ∀ d, d ∈ range D.dart → tutteFlip M d ∈ range D.dart := by rintro _ ⟨a, rfl⟩; exact ⟨_, h.flip a⟩
  exact ⟨fun h => by have := key _ h; rwa [P70.tutteFlip_involutive] at this, key d⟩

/-- The active side. -/
theorem Go.active (H : Go x z e) : ∃ A, lb A = z.frame.active ∧ A ∈ range z.disk.dart ∧ A ∉ range e.after.disk.dart ∧
    tutteFlip (ST1.representative x.1.1) A ∉ range e.after.disk.dart := by
  obtain ⟨a, -, h⟩ := P1312.mem_boundary.1 (P874.active_boundary H.ev.1)
  have h1 : z.disk.dart a ∉ range e.after.disk.dart := fun h1 => H.split.slot _ (.inr h1) h
  exact ⟨_, h, ⟨a, rfl⟩, h1, fun h2 => h1 ((range_flip H.after.toPlaced).1 h2)⟩

theorem side_cases (s t : F14.Side) : t = s ∨ t = s.other := by cases s <;> cases t <;> simp [F14.Side.other]

theorem other_stk {s : F14.Side} (h : e.after.frame.sideList s.other = z.frame.sideList s.other) :
    stk e.after.frame s.other = [e.after.frame.active] ++ (stk z.frame s.other).drop 1 := by unfold stk; rw [h]; rfl
end one

/-! ### Both scenes -/
section two
variable {k k' : ℕ} {x : FiniteSample k} {x' : FiniteSample k'} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}
  {z' : PeelState (ST1.representative x'.1.1)} {e' : PeelEvent (ST1.representative x'.1.1)}

/-- The ring of a step. -/
def ringOf (x : FiniteSample k) (z : PeelState (ST1.representative x.1.1)) (e : PeelEvent (ST1.representative x.1.1)) : List (TutteSide (ST1.representative x.1.1)) :=
  match e.step with
  | .bridge _ _ => []
  | .face _ _ => (facePanel x z e).sides 0 (facePanel x z e).outer

theorem step_list : P2046.stepSides (some z) e (facePanel x) = z.activeSides ++ ringOf x z e ++ e.child.sides := by
  unfold P2046.stepSides ringOf; dsimp only; cases e.step <;> rfl

theorem Go.plain (H : Go x z e) (t) : .inl t ∉ z.activeSides := P2138.active_base (P874.active_boundary H.ev.1) (exact_of H.loc)

/-- Pairs of a step: of the ring or of the child. -/
theorem step_tw (H : Go x z e) (H' : Go x' z' e') (hr : (ringOf x z e).length = (ringOf x' z' e').length) {t t'} :
    Tw (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) t t' ↔ Tw (ringOf x z e) (ringOf x' z' e') t t' ∨ Tw e.child.sides e'.child.sides t t' := by
  have h1 := P2138.active_length (P874.active_boundary H.ev.1) H.ev.1.1
  have h2 := P2138.active_length (P874.active_boundary H'.ev.1) H'.ev.1.1
  rw [step_list, step_list, Tw_append (by rw [List.length_append, List.length_append, h1, h2, hr]), Tw_append (h1.trans h2.symm)]
  refine or_congr_left ⟨fun h => h.resolve_left fun h => ?_, .inr⟩
  have := h.left
  rw [Fg_plain H.plain] at this; exact this

theorem step_fg (H : Go x z e) : Fg (P2046.stepSides (some z) e (facePanel x)) = Fg (ringOf x z e) ∪ Fg e.child.sides := by
  rw [step_list, Fg_append, Fg_append, Fg_plain H.plain, empty_union]

/-- The frame of the proof for both kinds of steps. -/
theorem adv_of (H : Go x z e) (H' : Go x' z' e') {φ} (C : Child e.child e'.child φ) (hr : Pair (ringOf x z e) (ringOf x' z' e'))
    (hm : ∀ t t', Tw (ringOf x z e) (ringOf x' z' e') t t' → Tw (ringOf x z e) (ringOf x' z' e') (nb (ST1.representative x.1.1) t) (nb (ST1.representative x'.1.1) t'))
    (off : ∀ t ∈ Fg (ringOf x z e), .inl t ∈ range z.disk.dart ∧ .inl t ∉ range e.child.dart ∧ .inl t ∉ range e.after.disk.dart)
    (off' : ∀ t ∈ Fg (ringOf x' z' e'), .inl t ∈ range z'.disk.dart ∧ .inl t ∉ range e'.child.dart ∧ .inl t ∉ range e'.after.disk.dart)
    (s : F14.Side) (h : ℕ) (R R' : List ℕ) (hR : R.length = R'.length) (h1 : stk e.after.frame s = R ++ (stk z.frame s).drop h)
    (h1' : stk e'.after.frame s = R' ++ (stk z'.frame s).drop h) (h0 : 0 < h) (h2 : h ≤ (stk z.frame s).length) (h2' : h ≤ (stk z'.frame s).length)
    (ho : e.after.frame.sideList s.other = z.frame.sideList s.other) (ho' : e'.after.frame.sideList s.other = z'.frame.sideList s.other)
    (gone : ∀ i < h, (∀ d, (stk z.frame s)[i]? = some (lb d) → d ∉ range e.after.disk.dart) ∧ ∀ d, (stk z'.frame s)[i]? = some (lb d) → d ∉ range e'.after.disk.dart)
    (new : ∀ i < R.length, ∀ d d', (stk e.after.frame s)[i]? = some (lb d) → (stk e'.after.frame s)[i]? = some (lb d') → Bs (ringOf x z e) (ringOf x' z' e') d d')
    (slot : ∀ i < h, ∀ d d', (stk z.frame s)[i]? = some (lb d) → (stk z'.frame s)[i]? = some (lb d') →
      Pos z z' (tutteFlip _ d) (tutteFlip _ d') ∨ Bs (ringOf x z e) (ringOf x' z' e') (tutteFlip _ d) (tutteFlip _ d') ∨ ∃ a, ¬ diskCrossed e.child.filling.2 a ∧ d = e.child.dart a ∧ d' = e'.child.dart (φ a))
    (kid : ∀ i < e.child.filling.1, ∀ a, boundaryDart e.child.filling.2 i = some a → Pos z z' (e.child.dart a) (e'.child.dart (φ a)) ∨
      Bs (ringOf x z e) (ringOf x' z' e') (e.child.dart a) (e'.child.dart (φ a)))
    (ring : ∀ d d', Bs (ringOf x z e) (ringOf x' z' e') d d' → Pos e.after e'.after d d' ∨ (d ∉ range e.after.disk.dart ∧ d' ∉ range e'.after.disk.dart ∧
      Pos z z' (tutteFlip _ d) (tutteFlip _ d')) ∨ ∃ a, ¬ diskCrossed e.child.filling.2 a ∧ d = e.child.dart a ∧ d' = e'.child.dart (φ a)) :
    Adv z e.after z' e'.after (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) := by
  have hC := H.split
  have hC' := H'.split
  have bsIff {d d'} : Bs (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) d d' ↔
      Bs (ringOf x z e) (ringOf x' z' e') d d' ∨ Bs e.child.sides e'.child.sides d d' := by
    unfold Bs
    simp only [step_tw H H' hr.len]
    constructor
    · rintro ⟨t, t', h | h, h'⟩
      · exact .inl ⟨t, t', h, h'⟩
      · exact .inr ⟨t, t', h, h'⟩
    · rintro (⟨t, t', h, h'⟩ | ⟨t, t', h, h'⟩)
      · exact ⟨t, t', .inl h, h'⟩
      · exact ⟨t, t', .inr h, h'⟩
  -- every base of the child is known
  have all (a) (ha : ¬ diskCrossed e.child.filling.2 a) : Pos z z' (e.child.dart a) (e'.child.dart (φ a)) ∨
      Bs (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) (e.child.dart a) (e'.child.dart (φ a)) := by
    by_cases hs : Slot e.child.filling.2 a
    · obtain ⟨i, hi, hi'⟩ := hs.lt
      exact (kid i hi a hi').imp id fun h => bsIff.2 (.inl h)
    · exact .inr (bsIff.2 (.inr (C.known a hs ha)))
  have turned (a) (ha : ¬ diskCrossed e.child.filling.2 a) : e.child.dart a ∉ range e.after.disk.dart ∧ e'.child.dart (φ a) ∉ range e'.after.disk.dart ∧
      (Pos z z' (tutteFlip _ (e.child.dart a)) (tutteFlip _ (e'.child.dart (φ a))) ∨
        Bs (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) (tutteFlip _ (e.child.dart a)) (tutteFlip _ (e'.child.dart (φ a)))) := by
    refine ⟨fun h => disjoint_left.1 hC.disj ⟨a, rfl⟩ h, fun h => disjoint_left.1 hC'.disj ⟨_, rfl⟩ h, ?_⟩
    rw [← H.child.flip, ← H'.child.flip, ← C.flip]
    exact all _ fun h => ha ((flip_crossed _ _).1 h)
  have plainFg {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) {t} (ht : t ∈ Fg D.sides) : .inl t ∈ range D.dart := (Fg_disk h).1 ht
  have act : (stk e.after.frame s)[0]? = some e.after.frame.active := rfl
  have shift : ∀ t, ∃ (h : ℕ) (R R' : List ℕ), R.length = R'.length ∧ stk e.after.frame t = R ++ (stk z.frame t).drop h ∧ stk e'.after.frame t = R' ++ (stk z'.frame t).drop h ∧
    h ≤ (stk z.frame t).length ∧ h ≤ (stk z'.frame t).length ∧ ∀ i < h, (∀ d, (stk z.frame t)[i]? = some (lb d) → d ∉ range e.after.disk.dart) ∧
      ∀ d, (stk z'.frame t)[i]? = some (lb d) → d ∉ range e'.after.disk.dart := by
    intro t
    rcases side_cases s t with rfl | rfl
    · exact ⟨h, R, R', hR, h1, h1', h2, h2', gone⟩
    · refine ⟨1, [e.after.frame.active], [e'.after.frame.active], rfl, other_stk ho, other_stk ho', by simp [stk], by simp [stk], fun i hi => ?_⟩
      obtain rfl : i = 0 := by omega
      exact gone 0 h0
  refine ⟨?_, fun t t' ht => (step_tw H H' hr.len).2 (((step_tw H H' hr.len).1 ht).imp (hm t t') (C.mate t t')), fun t ht => ?_, fun t ht => ?_, shift, ?_, ?_⟩
  · rw [step_list, step_list]
    have p1 : Pair z.activeSides z'.activeSides := Pair.plain ((P2138.active_length (P874.active_boundary H.ev.1) H.ev.1.1).trans
      (P2138.active_length (P874.active_boundary H'.ev.1) H'.ev.1.1).symm) H.plain H'.plain
    refine (p1.append hr ?_ ?_).append C.pair ?_ ?_
    · rw [Fg_plain H.plain]; exact empty_disjoint _
    · rw [Fg_plain H'.plain]; exact empty_disjoint _
    · rw [Fg_append, Fg_plain H.plain, empty_union]
      exact disjoint_left.2 fun t h1 h2 => (off t h1).2.1 (plainFg H.child h2)
    · rw [Fg_append, Fg_plain H'.plain, empty_union]
      exact disjoint_left.2 fun t h1 h2 => (off' t h1).2.1 (plainFg H'.child h2)
  · rw [step_fg H] at ht
    rcases ht with ht | ht
    · exact ⟨(off t ht).1, (off t ht).2.2⟩
    · have := plainFg H.child ht
      exact ⟨hC.child this, disjoint_left.1 hC.disj this⟩
  · rw [step_fg H'] at ht
    rcases ht with ht | ht
    · exact ⟨(off' t ht).1, (off' t ht).2.2⟩
    · have := plainFg H'.child ht
      exact ⟨hC'.child this, disjoint_left.1 hC'.disj this⟩
  · -- the slots of the next state
    have main : ∀ (i : ℕ) d d', (stk e.after.frame s)[i]? = some (lb d) → (stk e'.after.frame s)[i]? = some (lb d') →
        Pos z z' d d' ∨ Bs (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) d d' := by
      intro i d d' g1 g2
      rcases Nat.lt_or_ge i R.length with hi | hi
      · exact .inr (bsIff.2 (.inl (new i hi d d' g1 g2)))
      · rw [h1, List.getElem?_append_right hi, List.getElem?_drop] at g1
        rw [h1', List.getElem?_append_right (hR ▸ hi), List.getElem?_drop, ← hR] at g2
        exact .inl ⟨s, _, g1, g2⟩
    rintro d d' ⟨t, i, g1, g2⟩
    rcases side_cases s t with rfl | rfl
    · exact main i d d' g1 g2
    · cases i with
      | zero => exact main 0 d d' g1 g2
      | succ i =>
        rw [other_stk ho] at g1
        rw [other_stk ho'] at g2
        exact .inl ⟨s.other, i+1, g1, g2⟩
  · -- the pairs
    have main : ∀ (i : ℕ) d d', (stk z.frame s)[i]? = some (lb d) → (stk z'.frame s)[i]? = some (lb d') → i < h →
        d ∉ range e.after.disk.dart ∧ d' ∉ range e'.after.disk.dart ∧ (Pos z z' (tutteFlip _ d) (tutteFlip _ d') ∨
          Bs (P2046.stepSides (some z) e (facePanel x)) (P2046.stepSides (some z') e' (facePanel x')) (tutteFlip _ d) (tutteFlip _ d')) := by
      intro i d d' g1 g2 hi
      refine ⟨(gone i hi).1 d g1, (gone i hi).2 d' g2, ?_⟩
      rcases slot i hi d d' g1 g2 with h | h | ⟨a, ha, rfl, rfl⟩
      · exact .inl h
      · exact .inr (bsIff.2 (.inl h))
      · exact (turned a ha).2.2
    rintro d d' (⟨t, i, g1, g2⟩ | hb)
    · rcases side_cases s t with rfl | rfl
      · rcases Nat.lt_or_ge i h with hi | hi
        · exact .inr (main i d d' g1 g2 hi)
        · refine .inl ⟨t, R.length + (i - h), ?_, ?_⟩
          · rw [h1, List.getElem?_append_right (by omega), List.getElem?_drop, show h + (R.length + (i-h) - R.length) = i by omega, g1]
          · rw [h1', List.getElem?_append_right (by omega), List.getElem?_drop, show h + (R.length + (i-h) - R'.length) = i by omega, g2]
      · cases i with
        | zero => exact .inr (main 0 d d' g1 g2 h0)
        | succ i => exact .inl ⟨s.other, i+1, by rw [other_stk ho]; exact g1, by rw [other_stk ho']; exact g2⟩
    · rcases bsIff.1 hb with hb | ⟨t, t', ht, rfl, rfl⟩
      · rcases ring d d' hb with h | ⟨g1, g2, g3⟩ | ⟨a, ha, rfl, rfl⟩
        · exact .inl h
        · exact .inr ⟨g1, g2, .inl g3⟩
        · exact .inr (turned a ha)
      · obtain ⟨a, ha, h3, h4⟩ := C.of t t' ht
        rw [← h3, ← h4]
        exact .inr (turned a ha)
end two
end CriticalFK.P2128
#print axioms CriticalFK.P2128.adv_of
