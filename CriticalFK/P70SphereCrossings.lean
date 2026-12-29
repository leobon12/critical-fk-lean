import CriticalFK.P70SphereFaces

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def sphereFirst {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Dart m :=
  faceRotation T.1.val (sphereBase T h f)

def sphereSecond {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Dart m :=
  faceRotation T.1.val (sphereFirst T h f)

theorem sphereFirst_color {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereColor T h (sphereFirst T h f) = sphereBaseColor T h f := by
  rw [sphereFirst, coloring_face (sphereColor_spec T h).1, coloring_flip (sphereColor_spec T h).1]
  simp only [(sphereBase_spec T h f).2, ↓reduceIte]
  rfl

theorem sphereSecond_color {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    sphereColor T h (sphereSecond T h f) = !(sphereBaseColor T h f) := by
  rw [sphereSecond, coloring_face (sphereColor_spec T h).1, coloring_flip (sphereColor_spec T h).1]
  have hc : (sphereFirst T h f).1 ∈ T.2 := (sphereBase_crossed T h f).1
  rw [ite_eq_left hc, sphereFirst_color]

def sphereBlue {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Dart m :=
  if sphereBaseColor T h f then sphereFirst T h f else sphereSecond T h f

def sphereRed {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) : Dart m :=
  if sphereBaseColor T h f then sphereSecond T h f else sphereFirst T h f

theorem sphereBlue_spec {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceOf T.1 (sphereBlue T h f) = f ∧ (sphereBlue T h f).1 ∈ T.2 ∧
      sphereColor T h (sphereBlue T h f) = true := by
  unfold sphereBlue
  split
  · exact ⟨(faceOf_next _ _).trans (sphereBase_spec T h f).1,
      (sphereBase_crossed T h f).1, (sphereFirst_color T h f).trans ‹_›⟩
  · refine ⟨(faceOf_next _ _).trans ((faceOf_next _ _).trans (sphereBase_spec T h f).1),
      (sphereBase_crossed T h f).2, ?_⟩
    rw [sphereSecond_color]
    cases hb : sphereBaseColor T h f <;> simp_all

theorem sphereRed_spec {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) (f : Face T.1.val) :
    faceOf T.1 (sphereRed T h f) = f ∧ (sphereRed T h f).1 ∈ T.2 ∧
      sphereColor T h (sphereRed T h f) = false := by
  unfold sphereRed
  split
  · refine ⟨(faceOf_next _ _).trans ((faceOf_next _ _).trans (sphereBase_spec T h f).1),
      (sphereBase_crossed T h f).2, ?_⟩
    rw [sphereSecond_color, ‹sphereBaseColor T h f = true›]; rfl
  · refine ⟨(faceOf_next _ _).trans (sphereBase_spec T h f).1,
      (sphereBase_crossed T h f).1, ?_⟩
    rw [sphereFirst_color]
    cases hb : sphereBaseColor T h f <;> simp_all

theorem sphere_face_decomposition {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T)
    (f : Face T.1.val) (a : Dart m) (ha : faceOf T.1 a = f) :
    a = sphereBase T h f ∨ a = sphereBlue T h f ∨ a = sphereRed T h f := by
  have hm : a ∈ faceDarts T.1 f := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
  have he := sphere_face_darts T h (sphereBase T h f)
  rw [(sphereBase_spec T h f).1] at he
  rw [he] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  change a = sphereBase T h f ∨ a = sphereFirst T h f ∨ a = sphereSecond T h f at hm
  unfold sphereBlue sphereRed
  split <;> tauto

theorem sphereBlue_unique {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T)
    (f : Face T.1.val) (a : Dart m) (ha : faceOf T.1 a = f) (he : a.1 ∈ T.2)
    (hc : sphereColor T h a = true) : a = sphereBlue T h f := by
  rcases sphere_face_decomposition T h f a ha with hb | hb | hb
  · exact ((sphereBase_spec T h f).2 (hb ▸ he)).elim
  · exact hb
  · rw [hb, (sphereRed_spec T h f).2.2] at hc
    cases hc

theorem sphereRed_unique {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T)
    (f : Face T.1.val) (a : Dart m) (ha : faceOf T.1 a = f) (he : a.1 ∈ T.2)
    (hc : sphereColor T h a = false) : a = sphereRed T h f := by
  rcases sphere_face_decomposition T h f a ha with hb | hb | hb
  · exact ((sphereBase_spec T h f).2 (hb ▸ he)).elim
  · rw [hb, (sphereBlue_spec T h f).2.2] at hc
    cases hc
  · exact hb

def sphereBlueEquiv {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    Face T.1.val ≃ {a : Dart m // a.1 ∈ T.2 ∧ sphereColor T h a = true} where
  toFun f := ⟨sphereBlue T h f, (sphereBlue_spec T h f).2⟩
  invFun a := faceOf T.1 a.val
  left_inv f := (sphereBlue_spec T h f).1
  right_inv a := Subtype.ext (sphereBlue_unique T h _ a.val rfl a.property.1 a.property.2).symm

def sphereRedEquiv {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    Face T.1.val ≃ {a : Dart m // a.1 ∈ T.2 ∧ sphereColor T h a = false} where
  toFun f := ⟨sphereRed T h f, (sphereRed_spec T h f).2⟩
  invFun a := faceOf T.1 a.val
  left_inv f := (sphereRed_spec T h f).1
  right_inv a := Subtype.ext (sphereRed_unique T h _ a.val rfl a.property.1 a.property.2).symm

def sphereCrossFlip {m : ℕ+} (T : Decorated m) (h : IsColoredSphere T) :
    {a : Dart m // a.1 ∈ T.2 ∧ sphereColor T h a = true} ≃
      {a : Dart m // a.1 ∈ T.2 ∧ sphereColor T h a = false} where
  toFun a := ⟨edgeFlip m a.val, by
    constructor
    · simpa only [edgeFlip_apply] using a.property.1
    · rw [coloring_flip (sphereColor_spec T h).1, ite_eq_left a.property.1, a.property.2]; rfl⟩
  invFun a := ⟨edgeFlip m a.val, by
    constructor
    · simpa only [edgeFlip_apply] using a.property.1
    · rw [coloring_flip (sphereColor_spec T h).1, ite_eq_left a.property.1, a.property.2]; rfl⟩
  left_inv a := by apply Subtype.ext; simp [edgeFlip_apply]
  right_inv a := by apply Subtype.ext; simp [edgeFlip_apply]

#print axioms sphereBlueEquiv
#print axioms sphereRedEquiv
end CriticalFK.P70
