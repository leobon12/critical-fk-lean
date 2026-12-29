import CriticalFK.P29SquareSlices
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- Integrating square-boundary energy over scales produces the logarithm
needed to compare two radii at a single point. -/
theorem radial_square_log_bound (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {c p : ℂ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hs : closedBall c (6 * b) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * b), ‖fderiv ℝ f z‖ ^ 2 ≤ F z)
    (hp : dist p c ≤ a) :
    dist (f p) (f c) ^ 2 * Real.log (b / a) ≤ 128 * ∫ z, F z := by
  have hb : 0 < b := ha.trans_le hab
  have hi : IntegrableOn (fun t : ℝ => t⁻¹) (Ioc a b) := by
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact continuousOn_id.inv₀ (fun t ht => ne_of_gt (ha.trans_le ht.1))
  have hE := integrable_squareSliceEnergy hF c
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc a b),
      dist (f p) (f c) ^ 2 * t⁻¹ ≤ 32 * squareSliceEnergy F c t := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [radial_ae_square_energy f hA H h hb hs hF hF0 hFd] with t ht htab
    have ht0 : 0 < t := ha.trans htab.1
    have hrect : p ∈ rectangle (c.re - t) (c.re + t) (c.im - t) (c.im + t) := by
      have hre := (realPart_dist_le p c).trans (hp.trans htab.1.le)
      have him := (imagPart_dist_le p c).trans (hp.trans htab.1.le)
      rw [Real.dist_eq, abs_le] at hre him
      exact ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩,
        ⟨by linarith [him.1], by linarith [him.2]⟩⟩
    have hh := mul_le_mul_of_nonneg_right (ht ht0.le htab.2 p hrect) (inv_nonneg.mpr ht0.le)
    simpa only [mul_assoc, mul_right_comm _ (squareSliceEnergy F c t),
      mul_inv_cancel₀ ht0.ne', mul_one, one_mul] using hh
  have hint := integral_mono_ae (hi.const_mul (dist (f p) (f c) ^ 2))
    (hE.integrableOn.const_mul 32) hpoint
  rw [integral_const_mul, integral_const_mul] at hint
  have hinv : (∫ t in Ioc a b, t⁻¹) = Real.log (b / a) := by
    rw [← intervalIntegral.integral_of_le hab]
    exact integral_inv_of_pos ha hb
  rw [hinv] at hint
  have hupper := setIntegral_le_integral hE
    (Eventually.of_forall fun t => squareSliceEnergy_nonneg hF0 c t) (s := Ioc a b)
  rw [integral_squareSliceEnergy hF c] at hupper
  linarith

end CriticalFK.P29
