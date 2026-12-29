import CriticalFK.P70ColorUniqueness

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

variable {n m : ℕ+} {M : Decorated n} {T : Decorated m}

namespace OccurrenceEncoding

def sourceDarts (enc : OccurrenceEncoding M T) : Dart n ≃ Face T.1.val :=
  (triangleEquivDart M).symm.trans enc.faces.symm

def rawLift (enc : OccurrenceEncoding M T) : RawSide n ≃ Dart m :=
  (normalizeSide M).symm.trans enc.darts.symm

theorem darts_rawLift (enc : OccurrenceEncoding M T) (x : RawSide n) :
    enc.darts (enc.rawLift x) = (normalizeSide M).symm x := by
  exact enc.darts.apply_symm_apply _

theorem rawLift_flip (enc : OccurrenceEncoding M T) (x : RawSide n) :
    enc.rawLift (rawFlip M.1.val x) = edgeFlip m (enc.rawLift x) := by
  apply enc.darts.injective
  rw [enc.flip, darts_rawLift, darts_rawLift]
  apply (normalizeSide M).injective
  rw [Equiv.apply_symm_apply, normalize_flip, Equiv.apply_symm_apply]

theorem rawLift_base_face (enc : OccurrenceEncoding M T) (d : Dart n) :
    faceOf T.1 (enc.rawLift (.inr d)) = enc.sourceDarts d := by
  apply enc.faces.injective
  rw [enc.face_mk, darts_rawLift]
  change (triangleEquivDart M).symm d = enc.faces (enc.faces.symm ((triangleEquivDart M).symm d))
  rw [Equiv.apply_symm_apply]

theorem rawLift_flag_face (enc : OccurrenceEncoding M T) (t : ST1.Flag n) :
    faceOf T.1 (enc.rawLift (.inl t)) = enc.sourceDarts (rawTriangle M.2 t) := by
  apply enc.faces.injective
  rw [enc.face_mk, darts_rawLift]
  change triangleOf M t = enc.faces (enc.faces.symm ((triangleEquivDart M).symm (rawTriangle M.2 t)))
  rw [Equiv.apply_symm_apply, ← normalize_triangle, Equiv.symm_apply_apply]

theorem rawLift_crossed (enc : OccurrenceEncoding M T) (x : RawSide n) :
    (enc.rawLift x).1 ∈ T.2 ↔ ∃ t, x = .inl t := by
  rw [enc.crossed, darts_rawLift]
  cases x with
  | inl t => constructor <;> intro _ <;> exact ⟨t, rfl⟩
  | inr d =>
    change (∃ t, Sum.inr ((triangleEquivDart M).symm d) = Sum.inl t) ↔ _
    simp

theorem rawLift_color (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (t : ST1.Flag n) :
    sphereColor T h (enc.rawLift (.inl t)) = !t.2 := by
  rw [enc.color h, darts_rawLift]; rfl

theorem source_base (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereBase T h (enc.sourceDarts d) = enc.rawLift (.inr d) := by
  symm
  apply sphereBase_unique T h _ _ (enc.rawLift_base_face d)
  rw [enc.rawLift_crossed]
  simp

theorem source_pair (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereDualPair T h (enc.sourceDarts d) = enc.sourceDarts (edgeFlip n d) := by
  unfold sphereDualPair
  rw [enc.source_base h, ← enc.rawLift_flip]
  exact enc.rawLift_base_face (edgeFlip n d)

theorem source_color (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereBaseColor T h (enc.sourceDarts d) = decide (d.1 ∈ M.2) := by
  unfold sphereBaseColor
  rw [enc.source_base h, enc.color h, darts_rawLift]
  change Bool.not (triangleFlag M ((triangleEquivDart M).symm d)).2 = _
  change Bool.not (triangleFlag M (triangleOf M (d, decide (d.1 ∉ M.2)))).2 = _
  rw [triangleFlag_of_first M (d, decide (d.1 ∉ M.2)) rfl]
  simp

theorem source_blue (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereBlue T h (enc.sourceDarts d) = enc.rawLift (.inl (d, false)) := by
  symm
  apply sphereBlue_unique T h
  · simpa only [rawTriangle, Bool.false_eq_true, ↓reduceIte, ite_self] using
      enc.rawLift_flag_face (d, false)
  · exact (enc.rawLift_crossed _).mpr ⟨_, rfl⟩
  · exact enc.rawLift_color h (d, false)

theorem source_red (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereRed T h (sphereSeamPair T h (enc.sourceDarts d)) = enc.rawLift (.inl (d, true)) := by
  symm
  apply sphereRed_unique T h
  · rw [sphereSeamPair, enc.source_color h]
    have he := enc.rawLift_flag_face (d, true)
    by_cases hd : d.1 ∈ M.2
    · simpa only [rawTriangle, hd, decide_true, ↓reduceIte, enc.source_pair h] using he
    · simpa only [rawTriangle, hd, decide_false, Bool.false_eq_true, ↓reduceIte] using he
  · exact (enc.rawLift_crossed _).mpr ⟨_, rfl⟩
  · exact enc.rawLift_color h (d, true)

theorem source_rotation (enc : OccurrenceEncoding M T) (h : IsColoredSphere T) (d : Dart n) :
    sphereSourceRotation T h (enc.sourceDarts d) = enc.sourceDarts (M.1.val d) := by
  have he := sphereBlue_flip T h (enc.sourceDarts d)
  rw [enc.source_blue h, ← enc.rawLift_flip] at he
  change enc.rawLift (.inl (M.1.val d, true)) = sphereRed T h (sphereCrossPerm T h (enc.sourceDarts d)) at he
  rw [← enc.source_red h] at he
  have hr : Function.Injective (sphereRed T h) := by
    intro f g hfg
    exact (sphereRedEquiv T h).injective (Subtype.ext hfg)
  have hh := hr he
  have hh' := congrArg (sphereSeamPair T h) hh
  rw [sphereSeamPair_involutive T h _] at hh'
  exact hh'.symm

theorem source_root (enc : OccurrenceEncoding M T) :
    enc.sourceDarts (root n) = faceOf T.1 (root m) := by
  have he := enc.rawLift_flag_face (root n, false)
  have hr : enc.rawLift (.inl (root n, false)) = root m := by
    apply enc.darts.injective
    rw [darts_rawLift, enc.root_eq]; rfl
  rw [hr] at he
  simpa only [rawTriangle, Bool.false_eq_true, ↓reduceIte, ite_self] using he.symm

end OccurrenceEncoding
#print axioms OccurrenceEncoding.source_rotation
end CriticalFK.P70
