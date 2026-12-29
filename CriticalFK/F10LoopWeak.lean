import CriticalFK.F10LoopPolynomial
import Mathlib.Analysis.Real.Pi.Bounds

/-! Extension of the loop equation by approximation in the first derivative. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

theorem critical_affine_abs_le_one {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    |1 - (Real.pi / 2) * u| ≤ 1 := by
  rw [abs_le]
  have hpi := Real.pi_pos
  have hpi' := Real.pi_lt_four
  constructor <;> nlinarith [mul_nonneg hu.1 hpi.le, mul_le_mul_of_nonneg_left hu.2 hpi.le]

theorem oddPrimitive_continuous (p : Polynomial ℝ) : Continuous (oddPrimitive p) :=
  continuous_iff_continuousAt.mpr (fun u => (hasDerivAt_oddPrimitive p u).continuousAt)

theorem diskLoopResidual_eq_zero {f d : ℝ → ℝ}
    (hf : Continuous f) (hc : Continuous d) (h0 : f 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (d u) u) :
    diskLoopResidual f d = 0 := by
  have hsmall (ε : ℝ) (hε : 0 < ε) : |diskLoopResidual f d| ≤ 2 * ε := by
    obtain ⟨p, hp, hpf, hpair⟩ := oddPrimitive_approximation (by norm_num : (0 : ℝ) ≤ 1)
      hε h0 hd hc.continuousOn
    obtain ⟨M, hM⟩ := loopKernel_exists_bound h0 hd hc.continuousOn
    obtain ⟨N, hN⟩ := loopKernel_exists_bound (oddPrimitive_zero p)
      (fun u _ => hasDerivAt_oddPrimitive p u)
      (show ContinuousOn (fun u => p.eval (u ^ 2)) (Icc (0 : ℝ) 1) by fun_prop)
    have hA : |diskAverage (fun u => (1 - (Real.pi / 2) * u) * oddPrimitive p u) -
        diskAverage (fun u => (1 - (Real.pi / 2) * u) * f u)| ≤ ε := by
      rw [← diskAverage_sub
        (f := fun u => (1 - (Real.pi / 2) * u) * oddPrimitive p u)
        (g := fun u => (1 - (Real.pi / 2) * u) * f u)
        ((diskDensity_continuous.mul ((continuous_const.sub (continuous_id.const_mul _)).mul
          (oddPrimitive_continuous p))).intervalIntegrable _ _)
        ((diskDensity_continuous.mul ((continuous_const.sub (continuous_id.const_mul _)).mul hf)).intervalIntegrable _ _)]
      apply diskAverage_abs_le
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      rw [← mul_sub, abs_mul]
      calc
        _ ≤ 1 * (ε * u) := mul_le_mul (critical_affine_abs_le_one hu') (hpf u hu')
          (abs_nonneg _) zero_le_one
        _ ≤ ε := by nlinarith [hu.2]
    have hK : |doubleDiskAverage (loopKernel (oddPrimitive p) (fun u => p.eval (u ^ 2))) -
        doubleDiskAverage (loopKernel f d)| ≤ 2 * ε := by
      apply doubleDiskAverage_stability
        (loopKernel_measurable (oddPrimitive_continuous p).measurable (by fun_prop))
        (loopKernel_measurable hf.measurable hc.measurable) hN hM
      intro u hu v hv
      exact loopKernel_stability hu.1 hv.1 (hp u ⟨hu.1.le, hu.2⟩)
        (hpf u ⟨hu.1.le, hu.2⟩) (hpf v ⟨hv.1.le, hv.2⟩)
        (hpair u ⟨hu.1.le, hu.2⟩ v ⟨hv.1.le, hv.2⟩)
    have hc0 : 0 ≤ 1 / (4 * Real.pi) := by positivity
    have hc1 : 1 / (4 * Real.pi) ≤ 1 / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * Real.pi)).mpr
      linarith [Real.two_le_pi]
    have hR : |diskLoopResidual (oddPrimitive p) (fun u => p.eval (u ^ 2)) -
        diskLoopResidual f d| ≤ 2 * ε := by
      unfold diskLoopResidual
      rw [show ∀ A B C D : ℝ, (A - (1 / (4 * Real.pi)) * B) -
          (C - (1 / (4 * Real.pi)) * D) =
          (A - C) - (1 / (4 * Real.pi)) * (B - D) by intros; ring]
      calc
        _ ≤ _ := abs_sub _ _
        _ ≤ ε + (1 / (4 * Real.pi)) * (2 * ε) := by
          rw [abs_mul, abs_of_nonneg hc0]
          exact add_le_add hA (mul_le_mul_of_nonneg_left hK hc0)
        _ ≤ 2 * ε := by nlinarith
    simpa [diskLoopResidual_oddPrimitive] using hR
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra h
  have hpos : 0 < |diskLoopResidual f d| := lt_of_not_ge h
  have h := hsmall (|diskLoopResidual f d| / 4) (by positivity)
  linarith

end CriticalFK.F10
