import CriticalFK.P70Faces

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def nextGraphIso {α β : Type} (f : α → α) (g : β → β) (e : α ≃ β)
    (he : ∀ a, e (f a) = g (e a)) :
    relationGraph (fun a b => f a = b) ≃g relationGraph (fun a b => g a = b) where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧ (g (e a) = e b ∨ g (e b) = e a)) ↔
      (a ≠ b ∧ (f a = b ∨ f b = a))
    rw [← he a, ← he b]
    simp only [e.injective.eq_iff, ne_eq]

def relationFaceEquiv {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (he : ∀ a, e (faceRotation (representative T.2.val).1.val a) = tutteNext M (e a)) :
    Face (representative T.2.val).1.val ≃ TutteTriangle M :=
  (nextGraphIso _ _ e he).connectedComponentEquiv.trans (tutteFaceEquivTriangle M)

theorem relationFaceEquiv_mk {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (he : ∀ a, e (faceRotation (representative T.2.val).1.val a) = tutteNext M (e a))
    (a : Dart T.1) :
    relationFaceEquiv M T e he (faceOf (representative T.2.val).1 a) = sideTriangle M (e a) := rfl

theorem relation_volume {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (h : TutteRelation M T) : sphereVolume T = 2 * (n : ℕ) := by
  rcases h with ⟨e, hf, hn, hc, hr⟩
  exact (Fintype.card_congr (relationFaceEquiv M T e hn)).trans (triangle_card M)

def crossedFlag {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t)
    (a : {a : Dart T.1 // a.1 ∈ (representative T.2.val).2}) : Flag n :=
  ((hc a.val).mp a.property).choose

theorem crossedFlag_spec {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t)
    (a : {a : Dart T.1 // a.1 ∈ (representative T.2.val).2}) :
    e a.val = .inl (crossedFlag M T e hc a) := ((hc a.val).mp a.property).choose_spec

def crossedFlagEquiv {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t) :
    {a : Dart T.1 // a.1 ∈ (representative T.2.val).2} ≃ Flag n :=
  Equiv.ofBijective (crossedFlag M T e hc) ⟨by
    intro a b hab
    apply Subtype.ext
    apply e.injective
    rw [crossedFlag_spec M T e hc a, crossedFlag_spec M T e hc b, hab], by
    intro t
    obtain ⟨a, ha⟩ := e.surjective (.inl t)
    have hc' : a.1 ∈ (representative T.2.val).2 := (hc a).mpr ⟨t, ha⟩
    refine ⟨⟨a, hc'⟩, ?_⟩
    exact Sum.inl.inj ((crossedFlag_spec M T e hc ⟨a, hc'⟩).symm.trans ha)⟩

theorem crossed_face_iff {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hn : ∀ a, e (faceRotation (representative T.2.val).1.val a) = tutteNext M (e a))
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t)
    (a b : {a : Dart T.1 // a.1 ∈ (representative T.2.val).2}) :
    faceOf (representative T.2.val).1 a.val = faceOf (representative T.2.val).1 b.val ↔
      triangleOf M (crossedFlag M T e hc a) = triangleOf M (crossedFlag M T e hc b) := by
  rw [← (relationFaceEquiv M T e hn).injective.eq_iff,
    relationFaceEquiv_mk, relationFaceEquiv_mk,
    crossedFlag_spec M T e hc a, crossedFlag_spec M T e hc b]
  rfl

theorem crossed_flip_iff {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hf : ∀ a, e (edgeFlip T.1 a) = tutteFlip M (e a))
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t)
    (a b : {a : Dart T.1 // a.1 ∈ (representative T.2.val).2}) :
    edgeFlip T.1 a.val = b.val ↔
      across M.1.val 1 (crossedFlag M T e hc a) = crossedFlag M T e hc b := by
  rw [← e.injective.eq_iff, hf, crossedFlag_spec M T e hc a,
    crossedFlag_spec M T e hc b]
  simp only [tutteFlip, Sum.inl.injEq]

theorem flag_loop_adjacency {n : ℕ+} (M : Decorated n) (t u : Flag n) :
    (t ≠ u ∧ ((triangleOf M t = triangleOf M u ∨ across M.1.val 1 t = u) ∨
      (triangleOf M u = triangleOf M t ∨ across M.1.val 1 u = t))) ↔
      (interfaceGraph M.1.val M.2).Adj t u := by
  change _ ↔ (t ≠ u ∧ ((across M.1.val 1 t = u ∨ seam M t = u) ∨
    (across M.1.val 1 u = t ∨ seam M u = t)))
  rw [triangleOf_eq_iff, triangleOf_eq_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with ((h | h) | h) | ((h | h) | h)
    · exact (hne h.symm).elim
    · exact Or.inl (Or.inr h.symm)
    · exact Or.inl (Or.inl h)
    · exact (hne h).elim
    · exact Or.inr (Or.inr h.symm)
    · exact Or.inr (Or.inl h)
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with (h | h) | (h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl (Or.inr h.symm))
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl (Or.inr h.symm))

def relationLoopIso {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (e : Dart T.1 ≃ TutteSide M)
    (hf : ∀ a, e (edgeFlip T.1 a) = tutteFlip M (e a))
    (hn : ∀ a, e (faceRotation (representative T.2.val).1.val a) = tutteNext M (e a))
    (hc : ∀ a, a.1 ∈ (representative T.2.val).2 ↔ ∃ t, e a = .inl t) :
    loopGraph (representative T.2.val) ≃g interfaceGraph M.1.val M.2 where
  toEquiv := crossedFlagEquiv M T e hc
  map_rel_iff' := by
    intro a b
    change (interfaceGraph M.1.val M.2).Adj (crossedFlag M T e hc a) (crossedFlag M T e hc b) ↔ _
    rw [← flag_loop_adjacency]
    change _ ↔ (a ≠ b ∧
      ((faceOf _ a.val = faceOf _ b.val ∨ edgeFlip _ a.val = b.val) ∨
        (faceOf _ b.val = faceOf _ a.val ∨ edgeFlip _ b.val = a.val)))
    rw [crossed_face_iff M T e hn hc, crossed_face_iff M T e hn hc,
      crossed_flip_iff M T e hf hc, crossed_flip_iff M T e hf hc]
    have heq : crossedFlag M T e hc a = crossedFlag M T e hc b ↔ a = b :=
      (crossedFlagEquiv M T e hc).injective.eq_iff
    simp only [ne_eq, heq]

/-- Any realization of the occurrence permutations preserves the loop carrier. -/
theorem relation_loop_count {n : ℕ+} (M : Decorated n) (T : ColoredSphere)
    (h : TutteRelation M T) : sphereLoops T = interfaceCount M.1.val M.2 := by
  rcases h with ⟨e, hf, hn, hc, hr⟩
  exact Fintype.card_congr (relationLoopIso M T e hf hn hc).connectedComponentEquiv

#print axioms relation_volume
#print axioms relation_loop_count
end CriticalFK.P70
