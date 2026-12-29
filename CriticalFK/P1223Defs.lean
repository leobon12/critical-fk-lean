import IGBlueprint.Fields
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! P1223: the smoothed quadrant kernel. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint TopologicalSpace
namespace CriticalFK.P1223

/-- The mixed derivative (the same as `P1167.mixed`). -/
def mx (χ : ℂ → ℝ) (z : ℂ) : ℝ := fderiv ℝ (fun w => fderiv ℝ χ w 1) z Complex.I

/-- A smooth step at scale `1 / m`. -/
def G (m t : ℝ) : ℝ := Real.smoothTransition (m * t)

/-- A smoothed indicator of the quadrant. -/
def st (m : ℝ) (r : ℂ) : ℝ := G m r.re * G m r.im

/-- Its mixed derivative, a probability density. -/
def rho (m : ℝ) (r : ℂ) : ℝ := deriv (G m) r.re * deriv (G m) r.im

/-- A smooth cutoff with compact support in the half-plane. -/
def kap (w R m : ℝ) (p : ℂ) : ℝ :=
  Real.smoothTransition (m * p.im - 1) * (Real.smoothTransition (R - p.im / w) *
    (Real.smoothTransition (R - p.re) * Real.smoothTransition (R + p.re)))

def bmp (N : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨2 * N + 1, 2 * N + 2, by positivity, by linarith⟩

/-- The smoothed part of the box above and to the right of `q`. -/
def ker (w : ℝ) (N : ℕ) (m : ℝ) (q p : ℂ) : ℝ :=
  bmp N q * (kap w (N + 2) m p * st m (p - q))

/-- The closed box. -/
def box (w : ℝ) (N : ℕ) : Set ℂ := Icc (-(N : ℝ)) N ×ℂ Icc 0 (N * w)

/-- The common support of the kernels. -/
def KK (w : ℝ) (N : ℕ) (m : ℝ) : Compacts ℂ :=
  ⟨Icc (-((N : ℝ) + 2)) (N + 2) ×ℂ Icc (1 / m) ((N + 2) * w), isCompact_Icc.reProdIm isCompact_Icc⟩

theorem contDiff_G (m : ℝ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (G m) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

theorem G_nonneg (m t : ℝ) : 0 ≤ G m t := Real.smoothTransition.nonneg _
theorem G_le_one (m t : ℝ) : G m t ≤ 1 := Real.smoothTransition.le_one _

end CriticalFK.P1223
