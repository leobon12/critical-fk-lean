import CriticalFK.P70RawPlanarity

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def sphereSeamPair {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Face T.1.val :=
  if sphereBaseColor T h f then sphereDualPair T h f else f

theorem sphereSeamPair_color {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereBaseColor T h (sphereSeamPair T h f) = sphereBaseColor T h f := by
  unfold sphereSeamPair
  split
  · exact sphereBaseColor_pair T h f
  · rfl

theorem sphereSeamPair_involutive {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    Function.Involutive (sphereSeamPair T h) := by
  intro f
  unfold sphereSeamPair
  cases hc : sphereBaseColor T h f <;>
    simp [hc, sphereBaseColor_pair, sphereDualPair_involutive T h f]

def sphereSeamPerm {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) : Equiv.Perm (Face T.1.val) :=
  ⟨sphereSeamPair T h, sphereSeamPair T h, sphereSeamPair_involutive T h,
    sphereSeamPair_involutive T h⟩

def sphereCrossPerm {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) : Equiv.Perm (Face T.1.val) :=
  ((sphereBlueEquiv T h).trans (sphereCrossFlip T h)).trans (sphereRedEquiv T h).symm

def sphereSourceRotation {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) : Equiv.Perm (Face T.1.val) :=
  (sphereCrossPerm T h).trans (sphereSeamPerm T h)

theorem sphereBlue_flip {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    edgeFlip m (sphereBlue T h f) = sphereRed T h (sphereCrossPerm T h f) := by
  exact congrArg Subtype.val ((sphereRedEquiv T h).apply_symm_apply
    (sphereCrossFlip T h (sphereBlueEquiv T h f))).symm

theorem sphereRed_flip {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    edgeFlip m (sphereRed T h f) = sphereBlue T h ((sphereCrossPerm T h).symm f) := by
  have he := sphereBlue_flip T h ((sphereCrossPerm T h).symm f)
  rw [Equiv.apply_symm_apply] at he
  have hh := congrArg (edgeFlip m) he
  simpa only [edgeFlip_apply, Bool.not_not, Prod.eta] using hh.symm

abbrev PaletteSide {m : ℕ+} (T : Decorated m) := (Face T.1.val × Bool) ⊕ Face T.1.val

def spherePalette {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) : PaletteSide T ≃ Dart m where
  toFun
    | .inl (f, b) => if b then sphereRed T h (sphereSeamPair T h f) else sphereBlue T h f
    | .inr f => sphereBase T h f
  invFun a := if a.1 ∈ T.2 then
      if sphereColor T h a then .inl (faceOf T.1 a, false)
      else .inl (sphereSeamPair T h (faceOf T.1 a), true)
    else .inr (faceOf T.1 a)
  left_inv x := by
    cases x with
    | inl x =>
      rcases x with ⟨f, b⟩
      cases b <;> dsimp only <;>
        simp only [Bool.false_eq_true, ↓reduceIte, (sphereBlue_spec T h _).2.1,
          (sphereBlue_spec T h _).2.2, (sphereBlue_spec T h _).1,
          (sphereRed_spec T h _).2.1, (sphereRed_spec T h _).2.2,
          (sphereRed_spec T h _).1, sphereSeamPair_involutive T h _]
    | inr f =>
      dsimp only
      simp only [(sphereBase_spec T h f).2, ↓reduceIte, (sphereBase_spec T h f).1]
  right_inv a := by
    dsimp only
    by_cases ha : a.1 ∈ T.2
    · rw [ite_eq_left ha]
      cases hc : sphereColor T h a
      · simp only [Bool.false_eq_true, ↓reduceIte, sphereSeamPair_involutive T h _]
        exact (sphereRed_unique T h _ a rfl ha hc).symm
      · simp only [↓reduceIte]
        exact (sphereBlue_unique T h _ a rfl ha hc).symm
    · rw [ite_eq_right ha]
      exact (sphereBase_unique T h _ a rfl ha).symm

theorem sphereBase_next {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceRotation T.1.val (sphereBase T h f) =
      if sphereBaseColor T h f then sphereBlue T h f else sphereRed T h f := by
  cases hc : sphereBaseColor T h f <;> simp [sphereBlue, sphereRed, hc, sphereFirst]

theorem sphereBlue_next {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceRotation T.1.val (sphereBlue T h f) =
      if sphereBaseColor T h f then sphereRed T h f else sphereBase T h f := by
  have hcycle := (sphere_face_cycle T h (sphereBase T h f)).1
  cases hc : sphereBaseColor T h f <;>
    simp [sphereBlue, sphereRed, hc, sphereFirst, sphereSecond, hcycle]

theorem sphereRed_next {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceRotation T.1.val (sphereRed T h f) =
      if sphereBaseColor T h f then sphereBase T h f else sphereBlue T h f := by
  have hcycle := (sphere_face_cycle T h (sphereBase T h f)).1
  cases hc : sphereBaseColor T h f <;>
    simp [sphereBlue, sphereRed, hc, sphereFirst, sphereSecond, hcycle]

#print axioms spherePalette
end CriticalFK.P70
