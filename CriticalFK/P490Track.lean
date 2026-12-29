import CriticalFK.P490Attach
import CriticalFK.P165Walk

/-! P490: the states of one run: survivors, pieces, loose darts (the exposed ring links), the frontier vertices. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P490
open S03 Function I01 S08 S48 F14

variable {D : Filling}

/-- The states of a run which starts at `T`: side lengths `c i`, survivors `E i`. -/
structure Track (D : Filling) (T : Piece D) (b : SideLengths) (w : List Step) (l : List (Piece D))
    (c : ℕ → SideLengths) (E : ℕ → Piece D) : Prop where
  start : E 0 = T
  len0 : c 0 = b
  run : ∀ i ≤ w.length, Run D T b (w.take i) (l.take i ++ [E i])
  per : ∀ i ≤ w.length, (E i).filling.1 = (c i).perimeter
  last : l[w.length]? = some (E w.length)
  length : l.length = w.length + 1
  step : ∀ i (h : i < w.length), ∃ C E' : Piece (E i).filling, l[i]? = some ((E i).under C) ∧
    E (i+1) = (E i).under E' ∧ lengthStep (c i) w[i] = some (c (i+1)) ∧ Attach (E i).filling w[i] C E'

theorem exists_track {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} (h : Run D T b w l) :
    ∃ c E, Track D T b w l c E := by
  induction h with
  | stop E b h =>
    refine ⟨fun _ => b, fun _ => E, rfl, rfl, fun i hi => ?_, fun _ _ => h, rfl, rfl, fun i hi => absurd hi (by simp)⟩
    obtain rfl : i = 0 := by simpa using hi
    exact Run.stop E b h
  | step T b c a w l C E hT hc hC h hr ih =>
    obtain ⟨c', E', h'⟩ := ih
    refine ⟨fun i => i.casesOn b c', fun i => i.casesOn T E', rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | i) hi
      · simpa using Run.stop T b hT
      · have := h'.run i (by simpa using hi)
        exact Run.step T b c a _ _ C E hT hc hC h this
    · rintro (_ | i) hi
      · exact hT
      · exact h'.per i (by simpa using hi)
    · simpa using h'.last
    · simpa using h'.length
    · rintro (_ | i) hi
      · refine ⟨C, E, rfl, h'.start, ?_, h⟩
        change lengthStep b a = some (c' 0)
        rw [h'.len0]; exact hc
      · exact h'.step i (by simpa using hi)

section
variable {T : Piece D} {b : SideLengths} {w : List Step} {l : List (Piece D)} {c : ℕ → SideLengths} {E : ℕ → Piece D}

theorem Track.lens (h : Track D T b w l c E) {i : ℕ} (hi : i ≤ w.length) :
    beforeLengths b (asSequence w) i = some (c i) := by
  induction i with
  | zero => rw [h.len0]; rfl
  | succ i ih =>
    obtain ⟨C, E', -, -, h1, -⟩ := h.step i hi
    rw [P165.before_succ, ih (by omega)]
    have : asSequence w i = some w[i] := List.getElem?_eq_getElem hi
    simp only [Option.bind_some, this, h1]

/-- A dart in none of the pieces. -/
def Loose (l : List (Piece D)) (d : DiskDart D.2) : Prop := ∀ (i : ℕ) (P : Piece D), l[i]? = some P → ∀ a, d ≠ P.dart a

variable {β : Type*} {s : DiskDart D.2 → β}

/-- The cuts of all steps. -/
theorem Track.cuts (h : Track D T b w l c E) (hT : Sub D T) (hs : Turn T.filling (s ∘ T.dart)) {i : ℕ}
    (hi : i ≤ w.length) : Sub D (E i) ∧ Turn (E i).filling (s ∘ (E i).dart) := by
  induction i with
  | zero => rw [h.start]; exact ⟨hT, hs⟩
  | succ i ih =>
    obtain ⟨C, E', -, h1, h2, h3⟩ := h.step i hi
    obtain ⟨h4, h5⟩ := ih (by omega)
    have := attach_cut (h.per i (by omega)) h2 h3 h5
    rw [h1]
    exact ⟨h4.under this.subE, this.turn⟩

theorem Track.cut (h : Track D T b w l c E) (hT : Sub D T) (hs : Turn T.filling (s ∘ T.dart)) {i : ℕ}
    (hi : i < w.length) : ∃ C E' : Piece (E i).filling, l[i]? = some ((E i).under C) ∧
      E (i+1) = (E i).under E' ∧ Cut (E i).filling (c i) (c (i+1)) C E' (s ∘ (E i).dart) := by
  obtain ⟨C, E', h0, h1, h2, h3⟩ := h.step i hi
  exact ⟨C, E', h0, h1, attach_cut (h.per i hi.le) h2 h3 (h.cuts hT hs hi.le).2⟩

theorem dart_cast {P Q : Piece D} (e : P = Q) (y : DiskDart P.filling.2) : ∃ y', P.dart y = Q.dart y' := by
  subst e; exact ⟨y, rfl⟩

/-- Survivors contain all later pieces. -/
theorem Track.later (h : Track D T b w l c E) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    (∀ a, ∃ x, (E j).dart a = (E i).dart x) ∧ ∀ P, l[j]? = some P → ∀ a, ∃ x, P.dart a = (E i).dart x := by
  have h1 : ∀ a, ∃ x, (E j).dart a = (E i).dart x := by
    induction j, hij using Nat.le_induction with
    | base => exact fun a => ⟨a, rfl⟩
    | succ j hij ih =>
      obtain ⟨C, E', -, h1, -, -⟩ := h.step j hj
      rw [h1]; exact fun a => ih (by omega) (E'.dart a)
  refine ⟨h1, fun P hP a => ?_⟩
  rcases Nat.lt_or_ge j w.length with h2 | h2
  · obtain ⟨C, E', h3, -⟩ := h.step j h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    exact h1 (C.dart a)
  · obtain rfl : j = w.length := le_antisymm hj h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact h1 a

variable (hT : Sub D T) (hs : Turn T.filling (s ∘ T.dart))
include hT hs

/-- Detached pieces do not meet later survivors. -/
theorem Track.apart (h : Track D T b w l c E) {i j : ℕ} (hij : j < i) (hi : i ≤ w.length) {P : Piece D}
    (hP : l[j]? = some P) (a : DiskDart P.filling.2) (x : DiskDart (E i).filling.2) : P.dart a ≠ (E i).dart x := by
  obtain ⟨C, E', h1, h2, h3⟩ := h.cut hT hs (show j < w.length by omega)
  obtain rfl := Option.some.inj (hP.symm.trans h1)
  obtain ⟨y, hy⟩ := (h.later (show j + 1 ≤ i from hij) hi).1 x
  obtain ⟨y, hy'⟩ := dart_cast h2 y
  rw [hy, hy']
  exact fun h4 => h3.disj a y ((h.cuts hT hs (show j ≤ w.length by omega)).1.inj h4)

theorem Track.loose (h : Track D T b w l c E) {i : ℕ} (hi : i < w.length) {C E' : Piece (E i).filling}
    (hC : l[i]? = some ((E i).under C)) (hE : E (i+1) = (E i).under E') {x : DiskDart (E i).filling.2}
    (hx : Exposed C E' x) : Loose l ((E i).dart x) := by
  have hinj := (h.cuts hT hs hi.le).1.inj
  intro j P hP a he
  have hj : j ≤ w.length := by
    have := (List.getElem?_eq_some_iff.1 hP).1; have := h.length; omega
  rcases lt_trichotomy j i with h1 | rfl | h1
  · exact h.apart hT hs h1 hi.le hP a x he.symm
  · obtain rfl := Option.some.inj (hP.symm.trans hC)
    exact hx.1 a (hinj he)
  · obtain ⟨y, hy⟩ := (h.later (show i + 1 ≤ j from h1) hj).2 P hP a
    obtain ⟨y, hy'⟩ := dart_cast hE y
    rw [hy, hy'] at he
    exact hx.2 y (hinj he)

omit hT hs in
theorem lift_ringBase {T' : Piece D} (hT' : Sub D T') {R : DiskDart T'.filling.2 → Prop} {R' : DiskDart D.2 → Prop}
    (hR : ∀ x, R x → R' (T'.dart x)) {x : DiskDart T'.filling.2} (hx : RingBase R x) : RingBase R' (T'.dart x) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hx
  have e1 := hT'.next x h1
  have e2 := hT'.next _ fun h => h.uncrossed h4
  have e3 := hT'.next _ fun h => h.uncrossed h5
  refine ⟨e1.2, ?_⟩
  rw [← e1.1, ← e2.1, ← e3.1, h6]
  exact ⟨hR _ h2, hR _ h3, (hT'.cross _).1 h4, (hT'.cross _).1 h5, rfl⟩

/-- Every boundary dart of a survivor or of a piece is a boundary dart of `D` or a ring base. -/
theorem Track.slots (h : Track D T b w l c E) (hsl : ∀ a, Slot T.filling.2 a → Slot D.2 (T.dart a)) {i : ℕ}
    (hi : i ≤ w.length) :
    (∀ a, Slot (E i).filling.2 a → Slot D.2 ((E i).dart a) ∨ RingBase (Loose l) ((E i).dart a)) ∧
    ∀ P, l[i]? = some P → ∀ a, Slot P.filling.2 a → Slot D.2 (P.dart a) ∨ RingBase (Loose l) (P.dart a) := by
  have h1 : ∀ a, Slot (E i).filling.2 a → Slot D.2 ((E i).dart a) ∨ RingBase (Loose l) ((E i).dart a) := by
    induction i with
    | zero => rw [h.start]; exact fun a ha => .inl (hsl a ha)
    | succ i ih =>
      obtain ⟨C, E', h1, h2, h3⟩ := h.cut hT hs hi
      have hS := (h.cuts hT hs (show i ≤ w.length by omega)).1
      have hL := fun x hx => h.loose hT hs hi h1 h2 (x := x) hx
      rw [h2]
      intro a ha
      rcases h3.slotE a ha with h4 | h4
      · exact ih (by omega) _ h4
      · exact .inr (lift_ringBase hS hL h4)
  refine ⟨h1, fun P hP a ha => ?_⟩
  rcases Nat.lt_or_ge i w.length with h2 | h2
  · obtain ⟨C, E', h3, h4, h5⟩ := h.cut hT hs h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    rcases h5.slotC a ha with h6 | h6
    · exact h1 _ h6
    · exact .inr (lift_ringBase (h.cuts hT hs hi).1 (fun x hx => h.loose hT hs h2 h3 h4 hx) h6)
  · obtain rfl : i = w.length := le_antisymm hi h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact h1 a ha

theorem Track.piece (h : Track D T b w l c E) {i : ℕ} {P : Piece D} (hP : l[i]? = some P) : i ≤ w.length ∧ Sub D P := by
  have hj : i ≤ w.length := by
    have := (List.getElem?_eq_some_iff.1 hP).1; have := h.length; omega
  refine ⟨hj, ?_⟩
  rcases Nat.lt_or_ge i w.length with h2 | h2
  · obtain ⟨C, E', h3, h4, h5⟩ := h.cut hT hs h2
    obtain rfl := Option.some.inj (hP.symm.trans h3)
    exact (h.cuts hT hs hj).1.under h5.subC
  · obtain rfl : i = w.length := le_antisymm hj h2
    obtain rfl := Option.some.inj (hP.symm.trans h.last)
    exact (h.cuts hT hs hj).1

/-- The frontier vertices. -/
def Front (s : DiskDart D.2 → β) (w : List Step) (c : ℕ → SideLengths) (E : ℕ → Piece D) (i : ℕ) (o : Occurrence) (x : β) : Prop :=
  i ≤ w.length ∧ o.height ≤ (c i).get o.side ∧ At (E i).filling (s ∘ (E i).dart) (occSlot (c i) o) x

omit hT hs in
theorem Track.front_slot (h : Track D T b w l c E) {i : ℕ} (hi : i ≤ w.length) {a : DiskDart (E i).filling.2}
    (ha : Slot (E i).filling.2 a) : ∃ o, Front s w c E i o (s ((E i).dart a)) := by
  obtain ⟨m, hm, ha⟩ := ha.lt
  have hp := h.per i hi
  have hp' : (c i).perimeter = (c i).left + (c i).right + 2 := rfl
  have key : ∀ o : Occurrence, o.height ≤ (c i).get o.side → occSlot (c i) o = m → ∃ o, Front s w c E i o (s ((E i).dart a)) :=
    fun o h1 h2 => ⟨o, hi, h1, a, by rw [h2, ha], rfl⟩
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · exact key ⟨.right, (c i).right⟩ le_rfl (by
      simp only [occSlot]; rw [show (c i).left + 2 + (c i).right = (c i).perimeter by omega, Nat.mod_self])
  rcases Nat.lt_or_ge m ((c i).left + 2) with h1 | h1
  · exact key ⟨.left, (c i).left + 1 - m⟩ (by simp only [SideLengths.get]; omega) (by simp only [occSlot]; omega)
  · exact key ⟨.right, m - ((c i).left + 2)⟩ (by simp only [SideLengths.get]; omega) (by
      simp only [occSlot]; rw [Nat.mod_eq_of_lt (by omega)]; omega)

/-- Every loose link starts or ends at the frontier. -/
theorem Track.front_loose (h : Track D T b w l c E) {d : DiskDart D.2} (hd : Loose l d) (hc : diskCrossed D.2 d)
    (hdT : ∃ x, d = T.dart x) : ∃ i o, Front s w c E i o (s d) ∨ Front s w c E i o (s (diskFlip _ d)) := by
  have key : ∀ n i, i + n = w.length → (∃ x, d = (E i).dart x) →
      ∃ i o, Front s w c E i o (s d) ∨ Front s w c E i o (s (diskFlip _ d)) := by
    intro n
    induction n with
    | zero =>
      rintro i hi ⟨x, hx⟩
      obtain rfl : i = w.length := hi
      exact (hd _ _ h.last x hx).elim
    | succ n ih =>
      rintro i hi ⟨x, rfl⟩
      obtain ⟨C, E', h3, h4, h5⟩ := h.cut hT hs (show i < w.length by omega)
      have hS := (h.cuts hT hs (show i ≤ w.length by omega)).1
      by_cases hx : Exposed C E' x
      · obtain ⟨b, h6, h7⟩ := h5.ring x hx ((hS.cross x).2 hc)
        have h8 : Slot (E (i+1)).filling.2 (cast (by rw [h4]; rfl) b) ∧
            (E (i+1)).dart (cast (by rw [h4]; rfl) b) = (E i).dart (E'.dart b) := by
          generalize E (i+1) = F at h4; subst h4; exact ⟨h6, rfl⟩
        obtain ⟨o, ho⟩ := h.front_slot (s := s) (show i + 1 ≤ w.length by omega) h8.1
        rw [h8.2] at ho
        refine ⟨i + 1, o, h7.imp (fun h7 => ?_) fun h7 => ?_⟩
        · exact (show s ((E i).dart x) = s ((E i).dart (E'.dart b)) from h7) ▸ ho
        · rw [← hS.flip]
          exact (show s ((E i).dart (diskFlip _ x)) = s ((E i).dart (E'.dart b)) from h7) ▸ ho
      · unfold Exposed at hx
        rcases not_and_or.1 hx with hx | hx
        · push Not at hx
          obtain ⟨a, rfl⟩ := hx
          exact (hd _ _ h3 a rfl).elim
        · push Not at hx
          obtain ⟨a, rfl⟩ := hx
          exact ih (i+1) (by omega) (by rw [h4]; exact ⟨a, rfl⟩)
  obtain ⟨x, hx⟩ := hdT
  exact key w.length 0 (by omega) (by rw [h.start]; exact ⟨x, hx⟩)

/-- Persistence of an occurrence. -/
theorem Track.keep (h : Track D T b w l c E) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) {o : Occurrence}
    (ho : ∀ k, i ≤ k → k ≤ j → o.height ≤ (c k).get o.side) {x : β} (hx : Front s w c E i o x) :
    Front s w c E j o x := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    obtain ⟨-, h1, h2⟩ := ih (by omega) fun k h1 h2 => ho k h1 (by omega)
    obtain ⟨C, E', h3, h4, h5⟩ := h.cut hT hs (show j < w.length by omega)
    refine ⟨hj, ho _ (by omega) le_rfl, ?_⟩
    have := h5.keep o x h1 (ho _ (by omega) le_rfl) h2
    generalize E (j+1) = F at h4; subst h4; exact this

end
end CriticalFK.P490
