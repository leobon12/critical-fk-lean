import CriticalFK.F10BridgeKernel
import CriticalFK.F10RealFace
import CriticalFK.F10AverageSwap

/-! The loop equation gives the difference of two consecutive disk recursions. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def faceDifferenceKernel (p : ℕ) (u v : ℝ) : ℝ := u * criticalBase u ^ p / (u + v)

theorem faceDifferenceKernel_measurable (p : ℕ) :
    Measurable (Function.uncurry (faceDifferenceKernel p)) := by
  unfold Function.uncurry faceDifferenceKernel
  fun_prop

theorem faceDifferenceKernel_bound (p : ℕ) {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    |faceDifferenceKernel p u v| ≤ 1 := by
  unfold faceDifferenceKernel
  rw [abs_div, abs_mul, abs_of_pos hu.1, abs_of_pos (add_pos hu.1 hv.1), abs_pow]
  apply (div_le_iff₀ (add_pos hu.1 hv.1)).mpr
  have hp : |criticalBase u| ^ p ≤ 1 :=
    pow_le_one₀ (abs_nonneg (criticalBase u)) (criticalBase_abs_lt_one hu).le
  calc
    _ ≤ u * 1 := mul_le_mul_of_nonneg_left hp hu.1.le
    _ ≤ _ := by linarith [hv.1]

theorem bridgeKernel_measurable (p : ℕ) : Measurable (Function.uncurry (bridgeKernel p)) := by
  unfold Function.uncurry bridgeKernel
  fun_prop

theorem bridgeKernel_bound (p : ℕ) {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    |bridgeKernel p u v| ≤ p := by
  unfold bridgeKernel
  calc
    _ ≤ ∑ k ∈ Finset.range p, |criticalBase u ^ k * criticalBase v ^ (p - 1 - k)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range p, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, abs_pow, abs_pow]
      exact mul_le_one₀ (pow_le_one₀ (abs_nonneg _) (criticalBase_abs_lt_one hu).le)
        (by positivity) (pow_le_one₀ (abs_nonneg _) (criticalBase_abs_lt_one hv).le)
    _ = _ := by simp

theorem doubleDiskAverage_loopTest (p : ℕ) :
    doubleDiskAverage (loopKernel (loopTest p) (loopTestDeriv p)) =
      (Real.pi / 2) * ((spectralBridge p - spectralBridge (p + 1)) +
        2 * (spectralFace p - spectralFace (p + 1))) := by
  let B (u v : ℝ) := bridgeKernel p u v - bridgeKernel (p + 1) u v
  let R := faceDifferenceKernel p
  let T (u v : ℝ) := R u v + R v u
  have hB : Measurable (Function.uncurry B) :=
    (bridgeKernel_measurable p).sub (bridgeKernel_measurable (p + 1))
  have hR := faceDifferenceKernel_measurable p
  have hR' : Measurable (Function.uncurry (fun u v => R v u)) := hR.comp measurable_swap
  have hT : Measurable (Function.uncurry T) := hR.add hR'
  have hb : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |B u v| ≤ (p : ℝ) + (p + 1) := by
    intro u hu v hv
    exact (abs_sub _ _).trans (add_le_add (bridgeKernel_bound p hu hv)
      (by simpa using bridgeKernel_bound (p + 1) hu hv))
  have hr : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |R u v| ≤ 1 :=
    fun u hu v hv => faceDifferenceKernel_bound p hu hv
  have ht : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |T u v| ≤ 2 := by
    intro u hu v hv
    exact (abs_add_le _ _).trans (by linarith [hr u hu v hv, hr v hv u hu])
  have he : doubleDiskAverage (loopKernel (loopTest p) (loopTestDeriv p)) =
      doubleDiskAverage (fun u v => (Real.pi / 2) * (B u v + T u v)) := by
    apply doubleDiskAverage_congr
    intro u hu v hv
    rw [loopKernel_loopTest p hu.1 hv.1]
    dsimp [B, T, R, faceDifferenceKernel]
    rw [add_comm v u]
    ring
  rw [he, doubleDiskAverage_smul, doubleDiskAverage_add hB hT hb ht]
  have hbavg : doubleDiskAverage B = spectralBridge p - spectralBridge (p + 1) := by
    rw [show B = fun u v => bridgeKernel p u v - bridgeKernel (p + 1) u v from rfl,
      doubleDiskAverage_sub (bridgeKernel_measurable p) (bridgeKernel_measurable (p + 1))
        (fun u hu v hv => bridgeKernel_bound p hu hv)
        (fun u hu v hv => bridgeKernel_bound (p + 1) hu hv),
      doubleDiskAverage_bridgeKernel, doubleDiskAverage_bridgeKernel]
  have hravg : doubleDiskAverage R = spectralFace p - spectralFace (p + 1) :=
    (spectralFace_difference p).symm
  have htavg : doubleDiskAverage T = 2 * doubleDiskAverage R := by
    rw [show T = fun u v => R u v + R v u from rfl,
      doubleDiskAverage_add hR hR' hr (fun u hu v hv => hr v hv u hu),
      doubleDiskAverage_swap hR hr]
    ring
  rw [hbavg, htavg, hravg]

theorem diskLoopCoefficient_difference (p : ℕ) :
    criticalMoment (p + 1) - criticalMoment (p + 2) =
      (1 / 8) * (spectralBridge p - spectralBridge (p + 1)) +
      (1 / 4) * (spectralFace p - spectralFace (p + 1)) := by
  have hA : diskAverage (fun u => (1 - (Real.pi / 2) * u) * loopTest p u) =
      criticalMoment (p + 1) - criticalMoment (p + 2) := by
    rw [← diskAverage_criticalBase_sub (p + 1)]
    apply diskAverage_congr
    intro u _
    change criticalBase u * loopTest p u = _
    simp only [loopTest, pow_succ]
    ring
  have h := diskLoopResidual_loopTest p
  rw [diskLoopResidual, hA, doubleDiskAverage_loopTest] at h
  have he : ∀ A B : ℝ, (1 / (4 * Real.pi)) * ((Real.pi / 2) * (A + 2 * B)) =
      (1 / 8) * A + (1 / 4) * B := by
    intros A B
    field_simp [Real.pi_ne_zero]
    ring
  rw [he] at h
  linarith

end CriticalFK.F10
