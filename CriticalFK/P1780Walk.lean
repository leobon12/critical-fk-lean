import CriticalFK.P1780Split

/-! P1780: components of the sphere cut along a loop `A`, and which loops lie in front. -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P1780
open I01 S03 P490 P1335

/-- The component of a side in the sphere which is cut along `A`. -/
def rc (x : PalmSample) (A : Loop x) (y : T x) := (sideGraph x A).connectedComponentMk y

variable {x : PalmSample}

theorem flip_flip' (y : T x) : tutteFlip _ (tutteFlip _ y) = y := P70.tutteFlip_involutive _ y

theorem rel_const {α β : Type} {r : α → α → Prop} (f : α → β) (hf : ∀ a b, r a b → f a = f b) {a b : α}
    (h : (ST1.relationGraph r).Reachable a b) : f a = f b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h _ ih => exact (h.2.elim (fun h => hf _ _ h) fun h => (hf _ _ h).symm).trans ih

theorem rel_mk {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) :
    (ST1.relationGraph r).connectedComponentMk a = (ST1.relationGraph r).connectedComponentMk b := by
  by_cases hab : a = b
  · rw [hab]
  · exact SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ⟨hab, .inl h⟩

theorem rc_rot (A : Loop x) (y : T x) : rc x A (tutteNext _ y) = rc x A (tutteFlip _ y) :=
  (rel_mk (.inl (by rw [flip_flip']))).symm

theorem rc_flip {A : Loop x} {y : T x} (h : ∀ t, y = .inl t → loopAt x t ≠ A) : rc x A (tutteFlip _ y) = rc x A y :=
  (rel_mk (.inr ⟨rfl, h⟩)).symm

theorem rc_const {A : Loop x} {β : Type} (f : T x → β) (h1 : ∀ y, f (tutteNext _ y) = f (tutteFlip _ y))
    (h2 : ∀ y, (∀ t, y = .inl t → loopAt x t ≠ A) → f (tutteFlip _ y) = f y) {y z : T x} (h : rc x A y = rc x A z) : f y = f z := by
  refine rel_const f ?_ (SimpleGraph.ConnectedComponent.exact h)
  rintro a b (h | ⟨h, h'⟩)
  · rw [← h, h1, flip_flip']
  · rw [← h]; exact (h2 a h').symm

theorem loop_const {β : Type} (f : ST1.Flag (ST4.size x.1) → β) (h1 : ∀ t, f (ST1.across (P1177.sphere x).1.val 1 t) = f t)
    (h2 : ∀ t, f (seam (P1177.sphere x) t) = f t) {t u} (h : loopAt x t = loopAt x u) : f t = f u := by
  refine rel_const f ?_ (SimpleGraph.ConnectedComponent.exact h)
  rintro a b (h | h)
  · rw [← h, h1]
  · rw [← h]; exact (h2 a).symm

theorem loop_flip (t : ST1.Flag (ST4.size x.1)) : loopAt x (ST1.across (P1177.sphere x).1.val 1 t) = loopAt x t := P70.link_component _ t
theorem loop_seam (t : ST1.Flag (ST4.size x.1)) : loopAt x (seam (P1177.sphere x) t) = loopAt x t := P70.seam_component _ t

/-- The other flag of a triangle is one or two steps ahead. -/
theorem seam_cases (t : ST1.Flag (ST4.size x.1)) : tutteNext (P1177.sphere x) (.inl t) = .inl (seam (P1177.sphere x) t) ∨
    (∃ q, tutteNext (P1177.sphere x) (.inl t) = .inr q) ∧ tutteNext (P1177.sphere x) (tutteNext (P1177.sphere x) (.inl t)) = .inl (seam (P1177.sphere x) t) := by
  by_cases ht : P70.firstFlag (P1177.sphere x) t
  · exact .inl (P70.tutteNext_first _ t ht)
  · refine .inr ?_
    rw [P70.tutteNext_second _ t ht]
    exact ⟨⟨_, rfl⟩, congrArg Sum.inl (P70.triangleFlag_of_second _ t ht)⟩

/-- A loop other than `A` lies in one component. -/
theorem rc_loop {A : Loop x} {t u} (h : loopAt x t = loopAt x u) (hA : loopAt x t ≠ A) : rc x A (.inl t) = rc x A (.inl u) := by
  have key : (if loopAt x t = A then none else some (rc x A (.inl t))) = if loopAt x u = A then none else some (rc x A (.inl u)) := by
    refine loop_const (fun t => if loopAt x t = A then none else some (rc x A (.inl t))) (fun t => ?_) (fun t => ?_) h
    · rw [loop_flip]
      split_ifs with h
      · rfl
      · exact congrArg some (rc_flip (y := .inl t) fun s hs => by cases hs; exact h)
    · rw [loop_seam]
      split_ifs with h
      · rfl
      · congr 1
        have h0 : rc x A (tutteFlip _ (.inl t)) = rc x A (.inl t) := rc_flip (y := .inl t) fun s hs => by cases hs; exact h
        rcases seam_cases t with h1 | ⟨⟨q, hq⟩, h1⟩
        · rw [← h1, rc_rot, h0]
        · rw [← h1, rc_rot, hq, rc_flip (y := .inr q) (fun s hs => by cases hs), ← hq, rc_rot, h0]
  rw [ite_eq_right hA, ite_eq_right (h ▸ hA)] at key
  exact Option.some.inj key

theorem sep_iff {A : Loop x} {t} : Sep x A (loopAt x t) ↔ A ≠ loopAt x t ∧ A ≠ center x ∧ rc x A (.inl t) ≠ rc x A (.inl x.2.2) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1, fun he => h.2.2 t rfl (SimpleGraph.ConnectedComponent.exact he)⟩
  · refine fun h => ⟨h.1, h.2.1, fun u hu hr => h.2.2 ?_⟩
    exact (rc_loop hu.symm (Ne.symm h.1)).trans (SimpleGraph.ConnectedComponent.sound hr)

section half
variable {k : ℕ} {D : Disk k} {c : Bool} {L : Loop x} {j : DiskDart D → T x}

/-- What is constant at the vertices and along the edges of a disk is constant. -/
theorem Half.const (h : Half x D c L j) {β : Type} (f : T x → β) (h1 : ∀ y, f (tutteNext _ y) = f (tutteFlip _ y))
    (h2 : ∀ a, f (tutteFlip _ (j a)) = f (j a)) (a b : DiskDart D) : f (j a) = f (j b) := by
  obtain ⟨r, hr⟩ := bd_exists D (pos_of_dart a) 0
  have key : ∀ a, f (j a) = f (j r) := by
    refine connected D (fun a ha => by rw [Option.some.inj (hr.symm.trans ha)]) (fun a ha => ?_) (fun a ha => ?_)
    · rw [h.turn f h1, h.flip, h2, ha]
    · rw [h.flip, h2, ha]
  rw [key a, key b]

theorem Half.slot_base (h : Half x D c L j) {a} (ha : Slot D a) (t) : j a ≠ .inl t := fun ht => ha.uncrossed ((h.cross a).2 ⟨t, ht⟩)

/-- Loops which do not meet the boundary: a loop with a flag in the disk lies in the disk. -/
theorem Half.stay (h : Half x D c L j) {t u} (he : loopAt x t = loopAt x u) (ha : ∃ a, j a = .inl t) : ∃ a, j a = .inl u := by
  have h1 : ∀ t, (∃ a, j a = .inl t) → ∃ a, j a = .inl (ST1.across (P1177.sphere x).1.val 1 t) := by
    rintro t ⟨a, ha⟩; exact ⟨_, (h.flip a).trans (by rw [ha]; rfl)⟩
  have hn : ∀ {t a}, j a = .inl t → ¬ Slot D a := fun ha hs => h.slot_base hs _ ha
  have h2 : ∀ t, (∃ a, j a = .inl t) → ∃ a, j a = .inl (seam (P1177.sphere x) t) := by
    rintro t ⟨a, ha⟩
    have e1 := h.next a (hn ha)
    rcases seam_cases t with h1 | ⟨-, h1⟩
    · exact ⟨_, by rw [e1, ha, h1]⟩
    · exact ⟨_, by rw [h.next _ (fun hs => hn ha (slot_of_next hs)), e1, ha, h1]⟩
  have := loop_const (x := x) (fun t => ∃ a, j a = .inl t) (fun t => propext ⟨fun h => ?_, h1 t⟩) (fun t => propext ⟨fun h => ?_, h2 t⟩) he
  · exact this ▸ ha
  · have := h1 _ h; rwa [P70.across_involutive] at this
  · have := h2 _ h; rwa [P70.seam_involutive] at this

theorem Half.ne (h : Half x D c L j) {a t} (ha : j a = .inl t) : loopAt x t ≠ L := fun ht => h.off t ht a ha

/-- A loop without flags in the disk does not cut it. -/
theorem Half.whole (h : Half x D c L j) {A : Loop x} (hA : ∀ a t, j a = .inl t → loopAt x t ≠ A) (a b : DiskDart D) :
    rc x A (j a) = rc x A (j b) :=
  h.const (rc x A) (rc_rot A) (fun a => rc_flip (hA a)) a b

/-- The boundary of the disk is connected to the loop. -/
theorem Half.rim (h : Half x D c L j) {A : Loop x} (hA : A ≠ L) {a} (ha : Slot D a) {t} (ht : loopAt x t = L) :
    rc x A (j a) = rc x A (.inl t) := by
  obtain ⟨u, hu, hl⟩ := h.out a ha
  rw [← rc_loop (hl.trans ht.symm) (hl ▸ hA.symm), ← hu, rc_rot, rc_flip fun t ht => absurd ht (h.slot_base ha t)]

end half
end CriticalFK.P1780
