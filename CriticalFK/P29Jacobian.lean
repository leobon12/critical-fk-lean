import CriticalFK.P29Definitions
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! Area-formula consequences. Inverse property (N) is an explicit premise
of these intermediate lemmas, not a premise of the P29 target theorems. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem differentialMatrix_det (A : ℂ →L[ℝ] ℂ) :
    (S16.differentialMatrix A).det = A.det := by
  have hM : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI A.toLinearMap =
      S16.differentialMatrix A := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply, S16.differentialMatrix]
  rw [← hM, LinearMap.det_toMatrix]

theorem measurable_jacobian (f : ℂ → ℂ) :
    Measurable (fun x => (S16.differentialMatrix (fderiv ℝ f x)).det) := by
  simp_rw [differentialMatrix_det]
  exact ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)

/-- The image of a measurable set of differentiability points with zero
Jacobian has zero area. No null-set preservation theorem is used here. -/
theorem image_zero_jacobian_null (f : ℂ → ℂ) {E : Set ℂ} (hE : MeasurableSet E)
    (hd : ∀ x ∈ E, DifferentiableAt ℝ f x)
    (hJ : ∀ x ∈ E, (S16.differentialMatrix (fderiv ℝ f x)).det = 0) :
    volume (f '' E) = 0 := by
  apply le_antisymm _ bot_le
  calc
    volume (f '' E) ≤ ∫⁻ x in E, ENNReal.ofReal |(fderiv ℝ f x).det| :=
      addHaar_image_le_lintegral_abs_det_fderiv volume hE
        (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt)
    _ = ∫⁻ _x in E, (0 : ℝ≥0∞) := by
      apply setLIntegral_congr_fun hE
      intro x hx
      change ENNReal.ofReal |(fderiv ℝ f x).det| = 0
      rw [← differentialMatrix_det, hJ x hx]
      simp
    _ = 0 := by simp

/-- Inverse Lusin (N) rules out a positive-area zero-Jacobian set once
classical differentiability has been established. This is the last
measure-theoretic step in the nondegeneracy theorem. -/
theorem ae_jacobian_ne_zero_of_inverse_lusinN (f : OpenPartialHomeomorph ℂ ℂ)
    (hd : ∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x)
    (hN : LusinNOn f.symm f.target) :
    ∀ᵐ x ∂volume.restrict f.source,
      (S16.differentialMatrix (fderiv ℝ f x)).det ≠ 0 := by
  let E : Set ℂ := f.source ∩ {x | DifferentiableAt ℝ f x} ∩
    {x | (S16.differentialMatrix (fderiv ℝ f x)).det = 0}
  have hE : MeasurableSet E :=
    (f.open_source.measurableSet.inter (measurableSet_of_differentiableAt ℝ f)).inter
      (measurableSet_eq_fun (measurable_jacobian f) measurable_const)
  have him : volume (f '' E) = 0 := image_zero_jacobian_null f hE
    (fun _ hx => hx.1.2) (fun _ hx => hx.2)
  have hinv : volume (f.symm '' (f '' E)) = 0 := hN _
    (by rintro _ ⟨x, hx, rfl⟩; exact f.map_source hx.1.1) him
  have hnull : volume E = 0 := by
    apply measure_mono_null _ hinv
    intro x hx
    exact ⟨f x, ⟨x, hx, rfl⟩, f.left_inv hx.1.1⟩
  have hae : ∀ᵐ x ∂(volume : Measure ℂ), x ∉ E := by
    apply ae_iff.mpr
    exact measure_mono_null (fun x hx => not_not.mp hx) hnull
  rw [ae_restrict_iff' f.open_source.measurableSet] at hd ⊢
  filter_upwards [hd, hae] with x hdx hx hsource hzero
  exact hx ⟨⟨hsource, hdx hsource⟩, hzero⟩

/-- Orientation is needed only for the sign after nondegeneracy. -/
theorem ae_jacobian_pos_of_inverse_lusinN (f : OpenPartialHomeomorph ℂ ℂ)
    (hd : ∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x)
    (hN : LusinNOn f.symm f.target)
    (hsign : ∀ᵐ x ∂volume.restrict f.source,
      0 ≤ (S16.differentialMatrix (fderiv ℝ f x)).det) :
    ∀ᵐ x ∂volume.restrict f.source,
      0 < (S16.differentialMatrix (fderiv ℝ f x)).det := by
  filter_upwards [ae_jacobian_ne_zero_of_inverse_lusinN f hd hN, hsign] with x hx hs
  exact lt_of_le_of_ne hs (Ne.symm hx)

end CriticalFK.P29
