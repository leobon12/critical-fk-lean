import CriticalFK.P06OscillationKernel
import QuantumZipper.Proofs.LQG.KernelIdentities

/-! Exact identification of the model with Neumann boundary semicircle
averages. This checks the factor `sqrt 2` for every pair of centers/radii,
not just the increment inequality used in the tail proof. -/
noncomputable section
open MeasureTheory PositiveQMetric HigherDimLFPP QuantumZipper
open scoped RealInnerProductSpace ComplexConjugate

namespace CriticalFK.P06
open LQGMetric.CircleAvg

theorem boundary_circle_potential {s : ℝ} (hs : 0 < s) (y : ℝ) (z : ℂ) :
    KernelId.fcPot s (y : ℂ) z = -2 * circLog (y : ℂ) s z := by
  rw [KernelId.fcPot, KernelId.norm_sub_conj_swap, Complex.conj_ofReal,
    norm_sub_rev z (y : ℂ), circLog_eq_log_max hs]
  ring

theorem boundary_circle_kernel {s : ℝ} (hs : 0 < s) (x y r : ℝ) :
    kernelCov neumannH (foldedCircle (x : ℂ) r) (foldedCircle (y : ℂ) s) =
      -2 * circCov (x : ℂ) r (y : ℂ) s := by
  rw [KernelId.kernelCov_fc_eq_integral _ _ _ hs]
  simp_rw [boundary_circle_potential hs]
  rw [integral_const_mul, CircleMV.circleUnif_eq_circMeas,
    LQGDimension.Coupling.integral_circMeas_eq_circleAverage
      (continuous_circLog hs.ne' (y : ℂ)).aestronglyMeasurable]
  rfl

/-- The exact pinned Neumann covariance equals the covariance of the
`sqrt 2`-scaled circle vectors used by both P06 Gaussian estimates. -/
theorem neumann_semicircle_covariance {κ : Rd 2 → ℝ} (hκ : IsLFPPKernel κ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (x y : ℝ) :
    kernelCov2 neumannH
      (foldedCircle (x : ℂ) r, foldedCircle 0 1)
      (foldedCircle (y : ℂ) s, foldedCircle 0 1) =
    ⟪Real.sqrt 2 • circVec κ r (x : ℂ), Real.sqrt 2 • circVec κ s (y : ℂ)⟫ := by
  rw [kernelCov2]
  change kernelCov neumannH (foldedCircle (x : ℂ) r) (foldedCircle (y : ℂ) s) -
    kernelCov neumannH (foldedCircle (x : ℂ) r) (foldedCircle ((0 : ℝ) : ℂ) 1) -
    kernelCov neumannH (foldedCircle ((0 : ℝ) : ℂ) 1) (foldedCircle (y : ℂ) s) +
    kernelCov neumannH (foldedCircle ((0 : ℝ) : ℂ) 1) (foldedCircle ((0 : ℝ) : ℂ) 1) = _
  rw [boundary_circle_kernel hs, boundary_circle_kernel one_pos,
    boundary_circle_kernel hs, boundary_circle_kernel one_pos,
    real_inner_smul_left, real_inner_smul_right, inner_circVec hκ hr hs,
    ← mul_assoc, ← pow_two, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
    gffCircleCov_eq_incCov hr hs]
  simp only [Complex.ofReal_zero, incCov]
  ring

end CriticalFK.P06
