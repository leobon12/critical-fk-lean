import CriticalFK.F10FaceCoefficients
import CriticalFK.F10LoopWeak

/-! Divided differences for consecutive powers and the bridge coefficients. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def spectralBridge (p : ℕ) : ℝ :=
  ∑ k ∈ Finset.range p, criticalMoment k * criticalMoment (p - 1 - k)

def bridgeKernel (p : ℕ) (u v : ℝ) : ℝ :=
  ∑ k ∈ Finset.range p, criticalBase u ^ k * criticalBase v ^ (p - 1 - k)

def loopTest (p : ℕ) (u : ℝ) : ℝ := criticalBase u ^ p - criticalBase u ^ (p + 1)

def loopTestDeriv (p : ℕ) (u : ℝ) : ℝ :=
  -(Real.pi / 2) * p * criticalBase u ^ (p - 1) +
    (Real.pi / 2) * (p + 1) * criticalBase u ^ p

theorem loopTest_eq (p : ℕ) (u : ℝ) :
    loopTest p u = (Real.pi / 2) * u * criticalBase u ^ p := by
  simp only [loopTest, pow_succ]
  unfold criticalBase
  ring

theorem hasDerivAt_loopTest (p : ℕ) (u : ℝ) :
    HasDerivAt (loopTest p) (loopTestDeriv p u) u := by
  have h : HasDerivAt criticalBase (-(Real.pi / 2)) u := by
    convert! ((hasDerivAt_id u).const_mul (Real.pi / 2)).const_sub 1 using 1 <;> simp [criticalBase]
  convert! (h.pow p).sub (h.pow (p + 1)) using 1
  simp only [loopTestDeriv, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  ring

theorem diskLoopResidual_loopTest (p : ℕ) : diskLoopResidual (loopTest p) (loopTestDeriv p) = 0 := by
  apply diskLoopResidual_eq_zero
  · unfold loopTest
    fun_prop (disch := exact criticalBase_continuous)
  · unfold loopTestDeriv
    fun_prop (disch := exact criticalBase_continuous)
  · simp [loopTest, criticalBase]
  · exact fun u _ => hasDerivAt_loopTest p u

theorem bridgeKernel_mul_sub (p : ℕ) (u v : ℝ) :
    bridgeKernel p u v * (criticalBase u - criticalBase v) =
      criticalBase u ^ p - criticalBase v ^ p :=
  geom_sum₂_mul _ _ _

theorem loopSlope_loopTest (p : ℕ) (u v : ℝ) :
    loopSlope (loopTest p) (loopTestDeriv p) u v =
      (Real.pi / 2) * (bridgeKernel p u v - bridgeKernel (p + 1) u v) := by
  by_cases huv : u = v
  · subst v
    have he (n : ℕ) : bridgeKernel n u u = (n : ℝ) * criticalBase u ^ (n - 1) :=
      geom_sum₂_self _ _
    rw [loopSlope, if_pos rfl, he, he]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, loopTestDeriv]
    ring
  · rw [loopSlope, if_neg huv]
    apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm huv))).mpr
    have he : criticalBase u - criticalBase v = (Real.pi / 2) * (v - u) := by
      unfold criticalBase
      ring
    calc
      _ = (criticalBase u ^ p - criticalBase v ^ p) -
          (criticalBase u ^ (p + 1) - criticalBase v ^ (p + 1)) := by unfold loopTest; ring
      _ = bridgeKernel p u v * (criticalBase u - criticalBase v) -
          bridgeKernel (p + 1) u v * (criticalBase u - criticalBase v) := by
        rw [bridgeKernel_mul_sub, bridgeKernel_mul_sub]
      _ = _ := by rw [he]; ring

theorem doubleDiskAverage_bridgeKernel (p : ℕ) :
    doubleDiskAverage (bridgeKernel p) = spectralBridge p := by
  unfold bridgeKernel spectralBridge
  rw [doubleDiskAverage_sum_continuous]
  · apply Finset.sum_congr rfl
    intro k _
    rw [doubleDiskAverage_separable, diskAverage_criticalBase, diskAverage_criticalBase]
  · intro k
    unfold Function.uncurry
    fun_prop (disch := exact criticalBase_continuous)

theorem loopKernel_loopTest (p : ℕ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    loopKernel (loopTest p) (loopTestDeriv p) u v =
      (Real.pi / 2) * (bridgeKernel p u v - bridgeKernel (p + 1) u v) +
      (Real.pi / 2) * (u * criticalBase u ^ p / (u + v) +
        v * criticalBase v ^ p / (u + v)) := by
  rw [loopKernel, loopSlope_loopTest, loopTest_eq, loopTest_eq]
  ring

end CriticalFK.F10
