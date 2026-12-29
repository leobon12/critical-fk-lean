import CriticalFK.P2127Disk
import CriticalFK.P2138Steps

/-! P2128: two lists of Tutte sides, of two maps, which show the same picture (`Pair`): crossed sides at the same places, flags of the same half and with bases of the same
kind, and equal flags at the same pairs of places. A disk which is drawn in both maps gives such lists. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 P490 P656 P659 P2127

section one
variable {n : ℕ+} {M : ST1.Decorated n}

/-- The base of the triangle of a flag. -/
def bs (M : ST1.Decorated n) (t : ST1.Flag n) : TutteSide M := .inr (triangleOf M t)
/-- The flag on the other side of the base. -/
def op (M : ST1.Decorated n) (t : ST1.Flag n) : ST1.Flag n := ST1.across M.1.val (if t.1.1 ∈ M.2 then 2 else 0) t

theorem flip_bs (t : ST1.Flag n) : tutteFlip M (bs M t) = bs M (op M t) := P70.tutteFlip_triangleOf M t
theorem bs_seam (t : ST1.Flag n) : bs M (seam M t) = bs M t := congrArg Sum.inr (P70.triangleOf_seam M t)
theorem bs_eq {t u : ST1.Flag n} : bs M t = bs M u ↔ u = t ∨ u = seam M t :=
  ⟨fun h => (P70.triangleOf_eq_iff M t u).1 (Sum.inr_injective h), fun h => congrArg Sum.inr ((P70.triangleOf_eq_iff M t u).2 h)⟩
theorem seam_bit (t : ST1.Flag n) : (seam M t).2 = !t.2 := P70.across_bit _ _ _
theorem op_bit (t : ST1.Flag n) : (op M t).2 = !t.2 := P70.across_bit _ _ _

/-- The flag at a place of a list of sides. -/
def fl (l : List (TutteSide M)) (i : ℕ) (b : Bool) : Option (ST1.Flag n) := (l[i]?.bind crossedFlag).map fun t => if b then seam M t else t

theorem crossed_some {d : TutteSide M} {t} : crossedFlag d = some t ↔ d = .inl t := by cases d <;> simp [crossedFlag]

theorem fl_false {l : List (TutteSide M)} {i t} : fl l i false = some t ↔ l[i]? = some (.inl t) := by
  simp [fl, Option.bind_eq_some_iff, crossed_some]
theorem fl_true {l : List (TutteSide M)} {i t} : fl l i true = some t ↔ fl l i false = some (seam M t) := by
  simp only [fl, ite_true, Bool.false_eq_true, ite_false, Option.map_id', Option.map_eq_some_iff]
  constructor
  · rintro ⟨u, h, rfl⟩; rw [h, P70.seam_involutive]
  · intro h; exact ⟨_, h, P70.seam_involutive M t⟩
theorem fl_not {l : List (TutteSide M)} {i b t} (h : fl l i b = some t) : fl l i (!b) = some (seam M t) := by
  cases b
  · exact fl_true.2 (by rw [P70.seam_involutive]; exact h)
  · exact fl_true.1 h

/-- The flags of a list. -/
def Fg (l : List (TutteSide M)) : Set (ST1.Flag n) := {t | ∃ i b, fl l i b = some t}

theorem Fg.seam {l : List (TutteSide M)} {t} (h : t ∈ Fg l) : S03.seam M t ∈ Fg l := let ⟨i, b, h⟩ := h; ⟨i, !b, fl_not h⟩

theorem fl_append (l₁ l₂ : List (TutteSide M)) (i : ℕ) (b : Bool) : fl (l₁ ++ l₂) i b = if i < l₁.length then fl l₁ i b else fl l₂ (i - l₁.length) b := by
  by_cases h : i < l₁.length
  · rw [ite_eq_left h]; unfold fl; rw [List.getElem?_append_left h]
  · rw [ite_eq_right h]; unfold fl; rw [List.getElem?_append_right (by omega)]

theorem fl_lt {l : List (TutteSide M)} {i b t} (h : fl l i b = some t) : i < l.length := by
  by_contra hi
  simp [fl, List.getElem?_eq_none (not_lt.1 hi)] at h

theorem Fg_append (l₁ l₂ : List (TutteSide M)) : Fg (l₁ ++ l₂) = Fg l₁ ∪ Fg l₂ := by
  ext t
  constructor
  · rintro ⟨i, b, h⟩
    rw [fl_append] at h
    split_ifs at h
    · exact .inl ⟨i, b, h⟩
    · exact .inr ⟨_, b, h⟩
  · rintro (⟨i, b, h⟩ | ⟨i, b, h⟩)
    · exact ⟨i, b, by rw [fl_append, ite_eq_left (fl_lt h), h]⟩
    · exact ⟨l₁.length + i, b, by rw [fl_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, h]⟩

/-- Flags whose sides lie in a set closed under the seam. -/
theorem Fg_sub {l : List (TutteSide M)} {A : Set (TutteSide M)} (h : ∀ t, .inl t ∈ l → .inl t ∈ A ∧ .inl (S03.seam M t) ∈ A) {t} (ht : t ∈ Fg l) : .inl t ∈ A := by
  obtain ⟨i, b, h1⟩ := ht
  cases b
  · exact (h t (List.mem_of_getElem? (fl_false.1 h1))).1
  · have h2 := (h _ (List.mem_of_getElem? (fl_false.1 (fl_true.1 h1)))).2
    rwa [P70.seam_involutive] at h2
end one

section two
variable {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m}

/-- Same half, same kind of base. -/
def Fits (M : ST1.Decorated n) (N : ST1.Decorated m) (t : ST1.Flag n) (t' : ST1.Flag m) : Prop := t.2 = t'.2 ∧ (t.1.1 ∈ M.2 ↔ t'.1.1 ∈ N.2)

theorem Fits.seam {t t'} (h : Fits M N t t') : Fits M N (S03.seam M t) (S03.seam N t') := by
  refine ⟨by rw [seam_bit, seam_bit, h.1], ?_⟩
  rw [P70.seam_edge, P70.seam_edge]; exact h.2

/-- **The two lists show the same picture.** -/
structure Pair (l : List (TutteSide M)) (l' : List (TutteSide N)) : Prop where
  len : l.length = l'.length
  both : ∀ i, Option.Rel (Fits M N) (fl l i false) (fl l' i false)
  inj : ∀ i b j c, (fl l i b).isSome → (fl l i b = fl l j c ↔ fl l' i b = fl l' j c)

/-- The flags at one place of both lists. -/
def Tw (l : List (TutteSide M)) (l' : List (TutteSide N)) (t : ST1.Flag n) (t' : ST1.Flag m) : Prop := ∃ i b, fl l i b = some t ∧ fl l' i b = some t'

theorem Tw.seam {l : List (TutteSide M)} {l' : List (TutteSide N)} {t t'} (h : Tw l l' t t') : Tw l l' (S03.seam M t) (S03.seam N t') :=
  let ⟨i, b, h1, h2⟩ := h; ⟨i, !b, fl_not h1, fl_not h2⟩
theorem Tw.left {l : List (TutteSide M)} {l' : List (TutteSide N)} {t t'} (h : Tw l l' t t') : t ∈ Fg l := let ⟨i, b, h1, _⟩ := h; ⟨i, b, h1⟩
theorem Tw.right {l : List (TutteSide M)} {l' : List (TutteSide N)} {t t'} (h : Tw l l' t t') : t' ∈ Fg l' := let ⟨i, b, _, h1⟩ := h; ⟨i, b, h1⟩

section pair
variable {l : List (TutteSide M)} {l' : List (TutteSide N)}

theorem Pair.rel (H : Pair l l') (i : ℕ) (b : Bool) : Option.Rel (Fits M N) (fl l i b) (fl l' i b) := by
  cases b
  · exact H.both i
  · have h1 := H.both i
    cases h2 : fl l i true with
    | none =>
      cases h3 : fl l' i true with
      | none => exact .none
      | some t' =>
        rw [fl_true.1 h3] at h1
        cases h4 : fl l i false with
        | none => rw [h4] at h1; cases h1
        | some t => rw [show true = !false from rfl, fl_not h4] at h2; cases h2
    | some t =>
      rw [fl_true.1 h2] at h1
      cases h4 : fl l' i false with
      | none => rw [h4] at h1; cases h1
      | some t' =>
        rw [h4] at h1
        rw [show true = !false from rfl, fl_not h4]
        cases h1 with
        | some h1 => have := h1.seam; rw [P70.seam_involutive] at this; exact .some this

theorem Pair.right (H : Pair l l') {i b t} (h : fl l i b = some t) : ∃ t', fl l' i b = some t' ∧ Fits M N t t' := by
  have := H.rel i b
  rw [h] at this
  cases h' : fl l' i b with
  | none => rw [h'] at this; cases this
  | some t' => rw [h'] at this; cases this with | some h => exact ⟨_, rfl, h⟩
theorem Pair.left (H : Pair l l') {i b t'} (h : fl l' i b = some t') : ∃ t, fl l i b = some t ∧ Fits M N t t' := by
  have := H.rel i b
  rw [h] at this
  cases h' : fl l i b with
  | none => rw [h'] at this; cases this
  | some t => rw [h'] at this; cases this with | some h => exact ⟨_, rfl, h⟩

theorem Pair.fits (H : Pair l l') {t t'} (h : Tw l l' t t') : Fits M N t t' := by
  obtain ⟨i, b, h1, h2⟩ := h
  obtain ⟨u, h3, h4⟩ := H.right h1
  obtain rfl := Option.some.inj (h2.symm.trans h3); exact h4

/-- A pair of flags stands at every place where one of them stands. -/
theorem Pair.at (H : Pair l l') {t t'} (h : Tw l l' t t') (j c) : fl l j c = some t ↔ fl l' j c = some t' := by
  obtain ⟨i, b, h1, h2⟩ := h
  have := H.inj i b j c (by rw [h1]; rfl)
  rw [h1, h2] at this
  exact eq_comm.trans (this.trans eq_comm)
theorem Pair.fun_right (H : Pair l l') {t t' u'} (h : Tw l l' t t') (h' : Tw l l' t u') : t' = u' := by
  obtain ⟨i, b, h1, h2⟩ := h'
  exact Option.some.inj (((H.at h i b).1 h1).symm.trans h2)
theorem Pair.fun_left (H : Pair l l') {t u t'} (h : Tw l l' t t') (h' : Tw l l' u t') : t = u := by
  obtain ⟨i, b, h1, h2⟩ := h'
  exact Option.some.inj (((H.at h i b).2 h2).symm.trans h1)

/-- Flags with the same base. -/
theorem Pair.base (H : Pair l l') {t t' u u'} (h : Tw l l' t t') (h' : Tw l l' u u') : bs M t = bs M u ↔ bs N t' = bs N u' := by
  rw [bs_eq, bs_eq]
  constructor
  · rintro (rfl | rfl)
    · exact .inl (H.fun_right h' h)
    · exact .inr (H.fun_right h' h.seam)
  · rintro (rfl | rfl)
    · exact .inl (H.fun_left h' h)
    · exact .inr (H.fun_left h' h.seam)

/-- The other sides of two bases which are bases of a pair. -/
theorem Pair.across (H : Pair l l') {t t' u u'} (h : Tw l l' t t') (h' : Tw l l' u u') (e : bs M u = bs M (op M t)) (e' : bs N u' = bs N (op N t')) :
    Tw l l' (op M t) (op N t') := by
  have h1 := (H.fits h).1
  have h2 := (H.fits h').1
  rcases bs_eq.1 e with e | e <;> rcases bs_eq.1 e' with e' | e'
  · rw [e, e']; exact h'
  · exfalso
    have k1 := congrArg Prod.snd e
    have k2 := congrArg Prod.snd e'
    simp only [op_bit, seam_bit] at k1 k2
    rw [h1, k2, h2] at k1; revert k1; cases u'.2 <;> simp
  · exfalso
    have k1 := congrArg Prod.snd e
    have k2 := congrArg Prod.snd e'
    simp only [op_bit, seam_bit] at k1 k2
    rw [h1, k2, h2] at k1; revert k1; cases u'.2 <;> simp
  · rw [e, e']; exact h'.seam
end pair

/-- Two lists one after the other. -/
theorem Pair.append {l₁ l₂ : List (TutteSide M)} {l₁' l₂' : List (TutteSide N)} (H₁ : Pair l₁ l₁') (H₂ : Pair l₂ l₂') (h : Disjoint (Fg l₁) (Fg l₂))
    (h' : Disjoint (Fg l₁') (Fg l₂')) : Pair (l₁ ++ l₂) (l₁' ++ l₂') := by
  refine ⟨by rw [List.length_append, List.length_append, H₁.len, H₂.len], fun i => ?_, fun i b j c hs => ?_⟩
  · rw [fl_append, fl_append, ← H₁.len]
    split_ifs
    · exact H₁.both _
    · exact H₂.both _
  · rw [fl_append] at hs
    rw [fl_append, fl_append, fl_append, fl_append, ← H₁.len]
    split_ifs at hs ⊢ with h1 h2 h2
    · exact H₁.inj _ _ _ _ hs
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨t', ht', -⟩ := H₁.right ht
      rw [ht, ht']
      exact iff_of_false (fun e => disjoint_left.1 h ⟨_, _, ht⟩ ⟨_, _, e.symm⟩) fun e => disjoint_left.1 h' ⟨_, _, ht'⟩ ⟨_, _, e.symm⟩
    · obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
      obtain ⟨t', ht', -⟩ := H₂.right ht
      rw [ht, ht']
      exact iff_of_false (fun e => disjoint_left.1 h ⟨_, _, e.symm⟩ ⟨_, _, ht⟩) fun e => disjoint_left.1 h' ⟨_, _, e.symm⟩ ⟨_, _, ht'⟩
    · exact H₂.inj _ _ _ _ hs

theorem Tw_append {l₁ l₂ : List (TutteSide M)} {l₁' l₂' : List (TutteSide N)} (h : l₁.length = l₁'.length) {t t'} :
    Tw (l₁ ++ l₂) (l₁' ++ l₂') t t' ↔ Tw l₁ l₁' t t' ∨ Tw l₂ l₂' t t' := by
  constructor
  · rintro ⟨i, b, h1, h2⟩
    rw [fl_append] at h1 h2
    rw [← h] at h2
    split_ifs at h1 h2
    · exact .inl ⟨i, b, h1, h2⟩
    · exact .inr ⟨_, b, h1, h2⟩
  · rintro (⟨i, b, h1, h2⟩ | ⟨i, b, h1, h2⟩)
    · exact ⟨i, b, by rw [fl_append, ite_eq_left (fl_lt h1), h1], by rw [fl_append, ite_eq_left (fl_lt h2), h2]⟩
    · exact ⟨l₁.length + i, b, by rw [fl_append, ite_eq_right (by omega), Nat.add_sub_cancel_left, h1],
        by rw [fl_append, h, ite_eq_right (by omega), Nat.add_sub_cancel_left, h2]⟩

/-- Lists without crossed sides. -/
theorem Pair.plain {l : List (TutteSide M)} {l' : List (TutteSide N)} (h : l.length = l'.length) (h1 : ∀ t, .inl t ∉ l) (h2 : ∀ t, .inl t ∉ l') : Pair l l' := by
  have k1 : ∀ i, fl l i false = none := fun i => Option.eq_none_iff_forall_ne_some.2 fun t ht => h1 t (List.mem_of_getElem? (fl_false.1 ht))
  have k2 : ∀ i, fl l' i false = none := fun i => Option.eq_none_iff_forall_ne_some.2 fun t ht => h2 t (List.mem_of_getElem? (fl_false.1 ht))
  refine ⟨h, fun i => by rw [k1, k2]; exact .none, fun i b j c hs => ?_⟩
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 hs
  cases b
  · rw [k1] at ht; cases ht
  · rw [fl_true, k1] at ht; cases ht

theorem Fg_plain {l : List (TutteSide M)} (h1 : ∀ t, .inl t ∉ l) : Fg l = ∅ :=
  eq_empty_of_forall_notMem fun _ ht => (Fg_sub (A := ∅) (fun u hu => absurd hu (h1 u)) ht).elim

/-! ### One disk in two maps -/
section disk
variable {F : S08.Filling} {b : Bool} {d : DiskDart F.2 → TutteSide M} {d' : DiskDart F.2 → TutteSide N} {u : ST1.Flag n} {u' : ST1.Flag m}

theorem fl_disk (h : Located (⟨F, d, u, b⟩ : EmbeddedDisk M)) (i : ℕ) (c : Bool) (t : ST1.Flag n) :
    fl (EmbeddedDisk.sides ⟨F, d, u, b⟩) i c = some t ↔ ∃ a, spotDart F i c = some a ∧ d a = .inl t := spot_flag h i c t

theorem Fg_disk {D : EmbeddedDisk M} (h : Located D) {t} : t ∈ Fg D.sides ↔ .inl t ∈ range D.dart := by
  constructor
  · rintro ⟨i, c, h1⟩
    obtain ⟨a, -, h2⟩ := (spot_flag h i c t).1 h1
    exact ⟨a, h2⟩
  · rintro ⟨a, ha⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (P1313.mem_diskDarts D.filling.2 a)
    exact ⟨i, false, fl_false.2 (by unfold EmbeddedDisk.sides; rw [List.getElem?_map, hi, Option.map_some, ha])⟩

theorem pair_disk (h : Located (⟨F, d, u, b⟩ : EmbeddedDisk M)) (h' : Located (⟨F, d', u', b⟩ : EmbeddedDisk N)) (hd : Function.Injective d)
    (hd' : Function.Injective d') : Pair (EmbeddedDisk.sides ⟨F, d, u, b⟩) (EmbeddedDisk.sides ⟨F, d', u', b⟩) := by
  have both (i : ℕ) (c : Bool) : (fl (EmbeddedDisk.sides ⟨F, d, u, b⟩) i c = none ∧ fl (EmbeddedDisk.sides ⟨F, d', u', b⟩) i c = none) ∨
      ∃ a t t', d a = .inl t ∧ d' a = .inl t' ∧ fl (EmbeddedDisk.sides ⟨F, d, u, b⟩) i c = some t ∧ fl (EmbeddedDisk.sides ⟨F, d', u', b⟩) i c = some t' := by
    cases h1 : spotDart F i c with
    | none =>
      refine .inl ⟨Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_, Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_⟩
      · obtain ⟨a, h2, -⟩ := (fl_disk h i c t).1 ht; rw [h1] at h2; cases h2
      · obtain ⟨a, h2, -⟩ := (fl_disk h' i c t).1 ht; rw [h1] at h2; cases h2
    | some a =>
      obtain ⟨t, h2⟩ := spot_crossed h h1
      obtain ⟨t', h3⟩ := spot_crossed h' h1
      exact .inr ⟨a, t, t', h2, h3, (fl_disk h i c t).2 ⟨a, h1, h2⟩, (fl_disk h' i c t').2 ⟨a, h1, h3⟩⟩
  refine ⟨by simp [EmbeddedDisk.sides], fun i => ?_, fun i c j c' hs => ?_⟩
  · rcases both i false with ⟨h1, h2⟩ | ⟨a, t, t', h1, h2, h3, h4⟩
    · rw [h1, h2]; exact .none
    · rw [h3, h4]; exact .some (half h h' h1 h2)
  · rcases both i c with ⟨h1, h2⟩ | ⟨a, t, t', h1, h2, h3, h4⟩
    · rw [h1] at hs; cases hs
    rcases both j c' with ⟨g1, g2⟩ | ⟨a₁, t₁, t₁', g1, g2, g3, g4⟩
    · rw [h3, h4, g1, g2]; simp
    rw [h3, h4, g3, g4, Option.some.injEq, Option.some.injEq]
    constructor
    · rintro rfl
      obtain rfl := hd (h1.trans g1.symm)
      exact Sum.inl_injective (h2.symm.trans g2)
    · rintro rfl
      obtain rfl := hd' (h2.trans g2.symm)
      exact Sum.inl_injective (h1.symm.trans g1)

/-- A dart of the disk gives a pair of flags. -/
theorem tw_disk {a} {t t'} (ha : d a = .inl t) (ha' : d' a = .inl t') : Tw (EmbeddedDisk.sides ⟨F, d, u, b⟩) (EmbeddedDisk.sides ⟨F, d', u', b⟩) t t' := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (P1313.mem_diskDarts F.2 a)
  refine ⟨i, false, fl_false.2 ?_, fl_false.2 ?_⟩ <;> unfold EmbeddedDisk.sides <;> rw [List.getElem?_map, hi]
  · exact congrArg some ha
  · exact congrArg some ha'

theorem tw_dart (h : Located (⟨F, d, u, b⟩ : EmbeddedDisk M)) (h' : Located (⟨F, d', u', b⟩ : EmbeddedDisk N)) {t t'}
    (ht : Tw (EmbeddedDisk.sides ⟨F, d, u, b⟩) (EmbeddedDisk.sides ⟨F, d', u', b⟩) t t') : ∃ a, d a = .inl t ∧ d' a = .inl t' := by
  obtain ⟨i, c, h1, h2⟩ := ht
  obtain ⟨a, h3, h4⟩ := (fl_disk h i c t).1 h1
  obtain ⟨a', h5, h6⟩ := (fl_disk h' i c t').1 h2
  obtain rfl := Option.some.inj (h3.symm.trans h5)
  exact ⟨a, h4, h6⟩

/-- A base dart away from the rim is the base of a triangle of the disk. -/
theorem base_of {a : DiskDart F.2} (h1 : ¬ Slot F.2 a) (h2 : ¬ diskCrossed F.2 a) : ∃ c, diskCrossed F.2 c ∧ base F c = a := by
  obtain ⟨h3, h | h | h⟩ := P490.triangle h1
  · exact absurd h.1 h2
  · exact absurd h.1 h2
  · exact ⟨_, h.2.1, by unfold base; rw [ite_eq_left h.2.2, h3]⟩

theorem base_plain (h : Located (⟨F, d, u, b⟩ : EmbeddedDisk M)) {a t} (ha : d a = .inl t) : ¬ diskCrossed F.2 (base F a) := fun hc => by
  obtain ⟨v, hv⟩ := (h.cross _).1 hc
  have := (around h ha).2
  dsimp only at hv this
  rw [hv] at this; cases this
end disk
end two

/-- The flag whose base is a slot of the rim is not in the disk. -/
theorem slot_off {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : Located D) (hi : Function.Injective D.dart) {a : DiskDart D.filling.2} (ha : Slot D.filling.2 a)
    {t} (ht : D.dart a = bs M t) : .inl t ∉ range D.dart := by
  rintro ⟨c, hc⟩
  have h1 := (around h hc).2
  have h2 : base D.filling c = a := hi (h1.trans ht.symm)
  have hs : ¬ Slot D.filling.2 c := fun hs => hs.uncrossed ((h.cross c).2 ⟨t, hc⟩)
  rw [← h2] at ha
  unfold base at ha
  split_ifs at ha
  · exact hs (slot_of_next (slot_of_next ha))
  · exact hs (slot_of_next ha)

end CriticalFK.P2128
#print axioms CriticalFK.P2128.pair_disk
#print axioms CriticalFK.P2128.slot_off
