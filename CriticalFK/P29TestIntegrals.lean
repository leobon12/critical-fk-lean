import CriticalFK.P29Differentiability
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem integrableOn_fderiv_apply (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {E : Set ℂ} (hE : IsCompact E) (hsource : E ⊆ f.source) (v : ℂ) :
    IntegrableOn (fun x => fderiv ℝ f x v) E := by
  haveI : IsFiniteMeasure (volume.restrict E) := ⟨by simpa using hE.measure_lt_top (μ := volume)⟩
  have hsq := integrableOn_sq_norm_fderiv f K h hE hsource
  have hbound : IntegrableOn (fun x => (1 + ‖fderiv ℝ f x‖ ^ 2) * ‖v‖) E :=
    ((integrable_const (1 : ℝ)).add hsq).mul_const ‖v‖
  apply hbound.mono' (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    calc
      ‖fderiv ℝ f x v‖ ≤ ‖fderiv ℝ f x‖ * ‖v‖ := (fderiv ℝ f x).le_opNorm v
      _ ≤ (1 + ‖fderiv ℝ f x‖ ^ 2) * ‖v‖ := by
        gcongr
        nlinarith [sq_nonneg (‖fderiv ℝ f x‖ - 1)]

theorem integrableOn_sq_norm_fderiv_apply (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {E : Set ℂ} (hE : IsCompact E) (hsource : E ⊆ f.source) (v : ℂ) :
    IntegrableOn (fun x => ‖fderiv ℝ f x v‖ ^ 2) E := by
  have hsq := (integrableOn_sq_norm_fderiv f K h hE hsource).mul_const (‖v‖ ^ 2)
  apply hsq.mono' ((measurable_fderiv_apply_const ℝ f v).norm.pow_const 2).aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ f x).le_opNorm v) 2

theorem integrable_smul_of_compact_support {φ : ℂ → ℝ} {F : ℂ → ℂ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hF : IntegrableOn F (tsupport φ)) : Integrable (fun z => φ z • F z) := by
  apply (hF.continuousOn_smul hφ.continuousOn hc).integrable_of_forall_notMem_eq_zero
  intro z hz
  rw [image_eq_zero_of_notMem_tsupport hz, zero_smul]

theorem integrable_test_smul_derivative (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {φ : ℂ → ℝ} (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ f.source) (v : ℂ) :
    Integrable (fun z => φ z • fderiv ℝ f z v) :=
  integrable_smul_of_compact_support hφ hc (integrableOn_fderiv_apply f K h hc hs v)

theorem integrable_partial_test_smul (f : OpenPartialHomeomorph ℂ ℂ)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ f.source) (v : ℂ) :
    Integrable (fun z => fderiv ℝ φ z v • f z) := by
  have hd : Continuous (fun z => fderiv ℝ φ z v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  apply integrable_smul_of_compact_support hd (hc.fderiv_apply ℝ v)
  exact (f.continuousOn.mono ((tsupport_fderiv_apply_subset ℝ v).trans hs)).integrableOn_compact
    (hc.fderiv_apply ℝ v)

end CriticalFK.P29
