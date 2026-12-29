import CriticalFK.P70InversePalette

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

variable {n m : ℕ+} (T : Decorated m) (h : IsColoredSphere T)
  (hc : Fintype.card (Face T.1.val) = 2 * (n : ℕ))

def sphereDartLabel : Dart n ≃ Face T.1.val :=
  involutionDartEquiv (sphereDualPair T h) (sphereDualPair_involutive T h)
    (sphereDualPair_ne T h) (faceOf T.1 (root m)) n hc

theorem sphereDartLabel_flip (d : Dart n) :
    sphereDartLabel T h hc (edgeFlip n d) = sphereDualPair T h (sphereDartLabel T h hc d) :=
  involutionDartEquiv_flip _ _ _ _ _ _ d

theorem sphereDartLabel_root : sphereDartLabel T h hc (root n) = faceOf T.1 (root m) :=
  involutionDartEquiv_root _ _ _ _ _ _

def inverseRotation : Rotation n :=
  ((sphereDartLabel T h hc).trans (sphereSourceRotation T h)).trans (sphereDartLabel T h hc).symm

def inverseEdges : Finset (Edge n) :=
  Finset.univ.filter (fun e => sphereBaseColor T h (sphereDartLabel T h hc (e, false)) = true)

theorem inverseEdges_iff (d : Dart n) :
    d.1 ∈ inverseEdges T h hc ↔ sphereBaseColor T h (sphereDartLabel T h hc d) = true := by
  rcases d with ⟨e, b⟩
  cases b
  · simp only [inverseEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  · have he := congrArg (sphereBaseColor T h) (sphereDartLabel_flip T h hc (e, false))
    rw [sphereBaseColor_pair] at he
    change sphereBaseColor T h (sphereDartLabel T h hc (e, true)) = _ at he
    simp only [inverseEdges, Finset.mem_filter, Finset.mem_univ, true_and, he]

theorem sphereDartLabel_rotation (d : Dart n) :
    sphereDartLabel T h hc (inverseRotation T h hc d) =
      sphereSeamPair T h (sphereCrossPerm T h (sphereDartLabel T h hc d)) := by
  simp [inverseRotation, sphereSourceRotation, sphereSeamPerm]
  rfl

theorem sphereDartLabel_rotation_symm (d : Dart n) :
    sphereDartLabel T h hc ((inverseRotation T h hc).symm d) =
      (sphereCrossPerm T h).symm (sphereSeamPair T h (sphereDartLabel T h hc d)) := by
  simp [inverseRotation, sphereSourceRotation, sphereSeamPerm]
  rfl

def sphereRawDarts : RawSide n ≃ Dart m :=
  (Equiv.sumCongr (Equiv.prodCongr (sphereDartLabel T h hc) (Equiv.refl Bool))
    (sphereDartLabel T h hc)).trans (spherePalette T h)

theorem sphereRawDarts_blue (d : Dart n) :
    sphereRawDarts T h hc (.inl (d, false)) = sphereBlue T h (sphereDartLabel T h hc d) := rfl

theorem sphereRawDarts_red (d : Dart n) :
    sphereRawDarts T h hc (.inl (d, true)) =
      sphereRed T h (sphereSeamPair T h (sphereDartLabel T h hc d)) := rfl

theorem sphereRawDarts_base (d : Dart n) :
    sphereRawDarts T h hc (.inr d) = sphereBase T h (sphereDartLabel T h hc d) := rfl

theorem sphereRawDarts_flip (x : RawSide n) :
    sphereRawDarts T h hc (rawFlip (inverseRotation T h hc) x) =
      edgeFlip m (sphereRawDarts T h hc x) := by
  cases x with
  | inr d =>
    change sphereBase T h (sphereDartLabel T h hc (edgeFlip n d)) = _
    rw [sphereDartLabel_flip, sphereBase_pair]; rfl
  | inl x =>
    rcases x with ⟨d, b⟩
    cases b
    · change sphereRed T h (sphereSeamPair T h
        (sphereDartLabel T h hc (inverseRotation T h hc d))) = edgeFlip m (sphereBlue T h _)
      rw [sphereDartLabel_rotation, sphereSeamPair_involutive T h _, sphereBlue_flip]
    · change sphereBlue T h (sphereDartLabel T h hc ((inverseRotation T h hc).symm d)) =
        edgeFlip m (sphereRed T h (sphereSeamPair T h _))
      rw [sphereDartLabel_rotation_symm, sphereRed_flip]

theorem sphereRawDarts_next (x : RawSide n) :
    sphereRawDarts T h hc (rawNext (inverseEdges T h hc) x) =
      faceRotation T.1.val (sphereRawDarts T h hc x) := by
  have hl := sphereDartLabel_flip T h hc
  have hp := sphereBaseColor_pair T h
  cases x with
  | inr d =>
    rw [sphereRawDarts_base, sphereBase_next]
    by_cases hd : d.1 ∈ inverseEdges T h hc
    · have he := (inverseEdges_iff T h hc d).mp hd
      simp [rawNext, hd, he, sphereRawDarts_blue]
    · have he := mt (inverseEdges_iff T h hc d).mpr hd
      have he' : sphereBaseColor T h (sphereDartLabel T h hc d) = false := Bool.eq_false_iff.mpr he
      simp [rawNext, hd, he', sphereRawDarts_red, sphereSeamPair]
  | inl x =>
    rcases x with ⟨d, b⟩
    cases b
    · rw [sphereRawDarts_blue, sphereBlue_next]
      by_cases hd : d.1 ∈ inverseEdges T h hc
      · have he := (inverseEdges_iff T h hc d).mp hd
        simp [rawNext, rawSeam, hd, sphereRawDarts_red, hl, hp, he,
          sphereSeamPair, sphereDualPair_involutive T h _]
      · have he := mt (inverseEdges_iff T h hc d).mpr hd
        simp [rawNext, rawTriangle, hd, he, sphereRawDarts_base]
    · rw [sphereRawDarts_red, sphereRed_next, sphereSeamPair_color]
      by_cases hd : d.1 ∈ inverseEdges T h hc
      · have he := (inverseEdges_iff T h hc d).mp hd
        simp [rawNext, rawTriangle, hd, sphereRawDarts_base, hl, he, sphereSeamPair]
      · have he := mt (inverseEdges_iff T h hc d).mpr hd
        simp [rawNext, rawSeam, hd, he, sphereRawDarts_blue, sphereSeamPair]

def inverseRawEncoding : RawEncoding (inverseRotation T h hc) (inverseEdges T h hc) T where
  darts := (sphereRawDarts T h hc).symm
  flip a := by
    apply (sphereRawDarts T h hc).injective
    rw [Equiv.apply_symm_apply, sphereRawDarts_flip, Equiv.apply_symm_apply]
  face a := by
    apply (sphereRawDarts T h hc).injective
    rw [Equiv.apply_symm_apply, sphereRawDarts_next, Equiv.apply_symm_apply]

def inverseDecorated : Decorated n :=
  (⟨inverseRotation T h hc, (inverseRawEncoding T h hc).planar hc⟩, inverseEdges T h hc)

#print axioms inverseDecorated
end CriticalFK.P70
