import CriticalFK.P73LoopSubset

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open ST1 S03 Equiv SimpleGraph

variable {n : ℕ+}

abbrev CrossedDart (T : Decorated n) := {a : Dart n // a.1 ∈ T.2}

theorem triangle_other_unique {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (a : CrossedDart T) :
    ∃! b : CrossedDart T, b ≠ a ∧ faceOf T.1 b.val = faceOf T.1 a.val := by
  let s := (faceDarts T.1 (faceOf T.1 a.val)).filter (fun d => d.1 ∈ T.2)
  have ha : a.val ∈ s := by simp [s, faceDarts, a.property]
  have hs : s.card = 2 := (h.2.2.2.1 _ (crossed_not_boundary h a.property)).2
  obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hs
  have hax : a.val = x ∨ a.val = y := by simpa [hset] using ha
  have hmem : ∀ d, d ∈ s ↔ faceOf T.1 d = faceOf T.1 a.val ∧ d.1 ∈ T.2 := by
    intro d; simp [s, faceDarts]
  rcases hax with hx | hy
  · have hy' := (hmem y).mp (by simp [hset])
    refine ⟨⟨y, hy'.2⟩, ⟨fun he => hxy (hx.symm.trans (congrArg Subtype.val he).symm), hy'.1⟩, ?_⟩
    intro b hb
    have hb' : b.val = x ∨ b.val = y := by
      have hm := (hmem b.val).mpr ⟨hb.2, b.property⟩
      simpa [hset] using hm
    apply Subtype.ext
    exact hb'.resolve_left (fun hbx => hb.1 (Subtype.ext (hbx.trans hx.symm)))
  · have hx' := (hmem x).mp (by simp [hset])
    refine ⟨⟨x, hx'.2⟩, ⟨fun he => hxy ((congrArg Subtype.val he).trans hy), hx'.1⟩, ?_⟩
    intro b hb
    have hb' : b.val = x ∨ b.val = y := by
      have hm := (hmem b.val).mpr ⟨hb.2, b.property⟩
      simpa [hset] using hm
    apply Subtype.ext
    exact hb'.resolve_right (fun hby => hb.1 (Subtype.ext (hby.trans hy.symm)))

def triangleMate {p : ℕ} {T : Decorated n} (h : IsDisk p T) (a : CrossedDart T) :
    CrossedDart T := (triangle_other_unique h a).exists.choose

theorem triangleMate_ne {p : ℕ} {T : Decorated n} (h : IsDisk p T) (a : CrossedDart T) :
    triangleMate h a ≠ a := (triangle_other_unique h a).exists.choose_spec.1

theorem triangleMate_face {p : ℕ} {T : Decorated n} (h : IsDisk p T) (a : CrossedDart T) :
    faceOf T.1 (triangleMate h a).val = faceOf T.1 a.val :=
  (triangle_other_unique h a).exists.choose_spec.2

theorem triangleMate_unique {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (a b : CrossedDart T) (hne : b ≠ a) (hf : faceOf T.1 b.val = faceOf T.1 a.val) :
    b = triangleMate h a :=
  (triangle_other_unique h a).unique ⟨hne, hf⟩ ⟨triangleMate_ne h a, triangleMate_face h a⟩

theorem triangleMate_involutive {p : ℕ} {T : Decorated n} (h : IsDisk p T) :
    Function.Involutive (triangleMate h) := by
  intro a
  exact (triangleMate_unique h (triangleMate h a) a (triangleMate_ne h a).symm
    (triangleMate_face h a).symm).symm

def triangleMatePerm {p : ℕ} {T : Decorated n} (h : IsDisk p T) : Perm (CrossedDart T) :=
  (triangleMate_involutive h).toPerm

def crossedFlip (T : Decorated n) : Perm (CrossedDart T) :=
  (edgeFlip n).subtypePerm (fun a => by simp [P70.edgeFlip_apply])

theorem crossedFlip_apply (T : Decorated n) (a : CrossedDart T) :
    (crossedFlip T a).val = edgeFlip n a.val := rfl

theorem crossedFlip_involutive (T : Decorated n) : Function.Involutive (crossedFlip T) := by
  intro a
  apply Subtype.ext
  exact edgeFlip_involutive' a.val

theorem triangle_face_eq_iff {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    (a b : CrossedDart T) : faceOf T.1 a.val = faceOf T.1 b.val ↔
      b = a ∨ b = triangleMate h a := by
  constructor
  · intro hf
    by_cases he : b = a
    · exact Or.inl he
    · exact Or.inr (triangleMate_unique h a b he hf.symm)
  · rintro (rfl | rfl)
    · rfl
    · exact (triangleMate_face h a).symm

theorem triangle_orbit_cases (M : PlanarMap n) (a b : Dart n)
    (hdeg : faceDegree M (faceOf M a) = 3) (hf : faceOf M a = faceOf M b) :
    b = a ∨ b = faceRotation M.val a ∨ b = faceRotation M.val (faceRotation M.val a) := by
  have hperiod : Function.minimalPeriod (faceRotation M.val) a = 3 := by
    rw [← faceDegree_eq_period, hdeg]
  have hb : (faceRotation M.val).SameCycle a b := (face_eq_iff_sameCycle M a b).mp hf
  obtain ⟨i, hi⟩ := (permOrbitEquiv (faceRotation M.val) a).surjective ⟨b, hb⟩
  have hil : i.val < 3 := hperiod ▸ i.isLt
  have he : (faceRotation M.val)^[i.val] a = b := congrArg Subtype.val hi
  have hcases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (by simpa [h0] using he.symm)
  · exact Or.inr (Or.inl (by simpa [h1] using he.symm))
  · exact Or.inr (Or.inr (by simpa [h2, Function.iterate_succ_apply'] using he.symm))

theorem coloring_face_step {T : Decorated n} {c : Dart n → Bool} (hc : IsColoring T c)
    (a : Dart n) : c (faceRotation T.1.val a) = c (edgeFlip n a) := by
  exact (hc.1 (T.1.val.symm (edgeFlip n a))).symm.trans
    (congrArg c (T.1.val.apply_symm_apply (edgeFlip n a)))

theorem triangleMate_color {p : ℕ} {T : Decorated n} (h : IsDisk p T)
    {c : Dart n → Bool} (hc : IsColoring T c) (a : CrossedDart T) :
    c (triangleMate h a).val ≠ c a.val := by
  let φ := faceRotation T.1.val
  have hdeg := (h.2.2.2.1 _ (crossed_not_boundary h a.property)).1
  have hperiod : Function.minimalPeriod φ a.val = 3 := by
    rw [← faceDegree_eq_period, hdeg]
  have hne : φ a.val ≠ a.val := by
    intro he
    have hz := Function.iterate_injOn_Iio_minimalPeriod
      (by rw [hperiod]; omega : 1 < Function.minimalPeriod φ a.val)
      (by rw [hperiod]; omega : 0 < Function.minimalPeriod φ a.val) he
    omega
  have hne2 : φ (φ a.val) ≠ φ a.val := fun he => hne (φ.injective he)
  have hcross : c (edgeFlip n a.val) ≠ c a.val := ((hc.2 a.val).mp a.property).symm
  rcases triangle_orbit_cases T.1 a.val (triangleMate h a).val hdeg
    (triangleMate_face h a).symm with he | he | he
  · exact (triangleMate_ne h a (Subtype.ext he)).elim
  · rw [he, coloring_face_step hc]
    exact hcross
  · have hnon : (φ a.val).1 ∉ T.2 := by
      intro hm
      have hf : faceOf T.1 (φ a.val) = faceOf T.1 a.val :=
        (face_eq_iff_sameCycle T.1 _ _).mpr (Perm.SameCycle.apply_left .rfl)
      have hmate := triangleMate_unique h a ⟨φ a.val, hm⟩
        (fun eq => hne (congrArg Subtype.val eq)) hf
      have hval := congrArg Subtype.val hmate
      exact hne2 (he.symm.trans hval.symm)
    have hcol : c (edgeFlip n (φ a.val)) = c (φ a.val) := by
      by_contra hn
      exact hnon ((hc.2 (φ a.val)).mpr (fun he => hn he.symm))
    rw [he, coloring_face_step hc, hcol, coloring_face_step hc]
    exact hcross

#print axioms triangleMate_involutive
#print axioms triangleMate_color
end CriticalFK.P73
