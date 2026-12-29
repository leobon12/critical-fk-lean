import CriticalFK.S03DefsDisks

/-! Face incidences, crossings, colorings and triangle loops of a decorated map are
transported by the relabellings of ST1; the coloring with a prescribed boundary is unique. -/
noncomputable section
open scoped Classical BigOperators
namespace CriticalFK.P71
open ST1 S03

/-- A bijection which respects two relations is an isomorphism of the generated graphs. -/
def relIso {α β : Type} (r : α → α → Prop) (s : β → β → Prop) (e : α ≃ β)
    (h : ∀ a b, s (e a) (e b) ↔ r a b) : relationGraph r ≃g relationGraph s where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    change (e a ≠ e b ∧ (s (e a) (e b) ∨ s (e b) (e a))) ↔ (a ≠ b ∧ (r a b ∨ r b a))
    rw [h, h, ne_eq, e.injective.eq_iff]

theorem face_comm {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d)) (a : Dart e) :
    p (faceRotation T.1.val a) = faceRotation U.1.val (p a) := by
  change p (T.1.val.symm (edgeFlip e a)) = U.1.val.symm (edgeFlip e (p a))
  rw [Equiv.eq_symm_apply, ← hv, Equiv.apply_symm_apply, he]

def faceEquiv {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d)) : Face T.1.val ≃ Face U.1.val :=
  (relIso (fun a b => faceRotation T.1.val a = b) (fun a b => faceRotation U.1.val a = b) p
    (fun a b => by rw [← face_comm p he hv, p.injective.eq_iff])).connectedComponentEquiv

theorem faceEquiv_faceOf {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d)) (a : Dart e) :
    faceEquiv p he hv (faceOf T.1 a) = faceOf U.1 (p a) := rfl

theorem mem_faceDarts {e : ℕ+} (M : PlanarMap e) (f : Face M.val) (a : Dart e) :
    a ∈ faceDarts M f ↔ faceOf M a = f := by simp [faceDarts]

theorem mem_faceDarts_equiv {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d)) (f : Face T.1.val) (a : Dart e) :
    a ∈ faceDarts T.1 f ↔ p a ∈ faceDarts U.1 (faceEquiv p he hv f) := by
  rw [mem_faceDarts, mem_faceDarts, ← faceEquiv_faceOf p he hv, Equiv.apply_eq_iff_eq]

theorem faceDegree_equiv {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d)) (f : Face T.1.val) :
    faceDegree U.1 (faceEquiv p he hv f) = faceDegree T.1 f :=
  (Finset.card_equiv p fun a => mem_faceDarts_equiv p he hv f a).symm

theorem crossedDegree_equiv {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d))
    (ha : ∀ d, d.1 ∈ T.2 ↔ (p d).1 ∈ U.2) (f : Face T.1.val) :
    crossedDegree U (faceEquiv p he hv f) = crossedDegree T f := by
  refine (Finset.card_equiv p fun a => ?_).symm
  rw [Finset.mem_filter, Finset.mem_filter, mem_faceDarts_equiv p he hv f a, ha a]

theorem coloring_equiv {e : ℕ+} {T U : Decorated e} (p : Equiv.Perm (Dart e))
    (he : ∀ d, p (edgeFlip e d) = edgeFlip e (p d))
    (hv : ∀ d, p (T.1.val d) = U.1.val (p d))
    (ha : ∀ d, d.1 ∈ T.2 ↔ (p d).1 ∈ U.2) (c : Dart e → Bool) (hc : IsColoring T c) :
    IsColoring U (fun a => c (p.symm a)) := by
  constructor
  · intro a
    obtain ⟨b, rfl⟩ := p.surjective a
    simp only [← hv, Equiv.symm_apply_apply, hc.1 b]
  · intro a
    obtain ⟨b, rfl⟩ := p.surjective a
    simp only [← he, Equiv.symm_apply_apply, ← ha, hc.2 b]

theorem isDisk_of_isom {e : ℕ+} {q : ℕ} {T U : Decorated e} (h : Isom T U)
    (hT : IsDisk q T) : IsDisk q U := by
  obtain ⟨p, hr, he, hv, ha⟩ := h
  obtain ⟨h0, h1, h2, h3, c, hc, hb⟩ := hT
  have hroot : faceEquiv p he hv (faceOf T.1 (root e)) = faceOf U.1 (root e) := by
    rw [faceEquiv_faceOf, hr]
  refine ⟨h0, ?_, ?_, ?_, _, coloring_equiv p he hv ha c hc, ?_⟩
  · rw [← hroot, faceDegree_equiv, h1]
  · rw [← hroot, crossedDegree_equiv p he hv ha, h2]
  · intro f hf
    obtain ⟨g, rfl⟩ := (faceEquiv p he hv).surjective f
    rw [faceDegree_equiv, crossedDegree_equiv p he hv ha]
    exact h3 g fun hg => hf (by rw [hg, hroot])
  · intro a hm
    obtain ⟨b, rfl⟩ := p.surjective a
    rw [← hroot, ← mem_faceDarts_equiv] at hm
    simpa using hb b hm

theorem isColoredSphere_of_isom {e : ℕ+} {T U : Decorated e} (h : Isom T U)
    (hT : IsColoredSphere T) : IsColoredSphere U := by
  obtain ⟨p, hr, he, hv, ha⟩ := h
  obtain ⟨h3, c, hc, hb, hb'⟩ := hT
  have hr' : p.symm (root e) = root e := by rw [Equiv.symm_apply_eq, hr]
  have hf' : p.symm (edgeFlip e (root e)) = edgeFlip e (root e) := by
    rw [Equiv.symm_apply_eq, he, hr]
  refine ⟨?_, _, coloring_equiv p he hv ha c hc, ?_, ?_⟩
  · intro f
    obtain ⟨g, rfl⟩ := (faceEquiv p he hv).surjective f
    rw [faceDegree_equiv, crossedDegree_equiv p he hv ha]
    exact h3 g
  · simpa only [hr'] using hb
  · simpa only [hf'] using hb'

theorem loopCount_isom {e : ℕ+} {T U : Decorated e} (h : Isom T U) :
    loopCount T = loopCount U := by
  obtain ⟨p, hr, he, hv, ha⟩ := h
  refine Fintype.card_congr (relIso _ _ (p.subtypeEquiv ha) ?_).connectedComponentEquiv
  intro a b
  change (faceOf U.1 (p a.val) = faceOf U.1 (p b.val) ∨ edgeFlip e (p a.val) = p b.val) ↔
    (faceOf T.1 a.val = faceOf T.1 b.val ∨ edgeFlip e a.val = b.val)
  rw [← faceEquiv_faceOf p he hv, ← faceEquiv_faceOf p he hv, Equiv.apply_eq_iff_eq,
    ← he, Equiv.apply_eq_iff_eq]

/-- Two colorings of the same crossings which agree at one dart agree everywhere. -/
theorem coloring_unique {e : ℕ+} {T : Decorated e} {c c' : Dart e → Bool}
    (hc : IsColoring T c) (hc' : IsColoring T c') (a₀ : Dart e) (h₀ : c a₀ = c' a₀) :
    c = c' := by
  have rot : ∀ a, c (T.1.val a) = c' (T.1.val a) ↔ c a = c' a := by
    intro a; rw [hc.1, hc'.1]
  have flip : ∀ a, c (edgeFlip e a) = c' (edgeFlip e a) ↔ c a = c' a := by
    intro a
    have h := (hc.2 a).symm.trans (hc'.2 a)
    revert h
    cases c a <;> cases c' a <;> cases c (edgeFlip e a) <;> cases c' (edgeFlip e a) <;> simp
  have step : ∀ a b, (clusterGraph T.1.val Finset.univ).Adj a b → c a = c' a → c b = c' b := by
    rintro a b ⟨-, (h | ⟨-, h⟩) | (h | ⟨-, h⟩)⟩ hab
    · rw [← h]; exact (rot a).2 hab
    · rw [← h]; exact (flip a).2 hab
    · rw [← h] at hab; exact (rot b).1 hab
    · rw [← h] at hab; exact (flip b).1 hab
  funext b
  obtain ⟨w⟩ := T.1.property.1 a₀ b
  induction w with
  | nil => exact h₀
  | cons h _ ih => exact ih (step _ _ h h₀)

theorem disk_coloring {e : ℕ+} {q : ℕ} {T : Decorated e} (hT : IsDisk q T) :
    ∃! c : Dart e → Bool, IsColoring T c ∧
      ∀ a ∈ faceDarts T.1 (faceOf T.1 (root e)), c a = true := by
  obtain ⟨-, -, -, -, c, hc, hb⟩ := hT
  refine ⟨c, ⟨hc, hb⟩, fun c' h => ?_⟩
  have hr : root e ∈ faceDarts T.1 (faceOf T.1 (root e)) := (mem_faceDarts _ _ _).2 rfl
  exact coloring_unique h.1 hc (root e) ((h.2 _ hr).trans (hb _ hr).symm)

end CriticalFK.P71
