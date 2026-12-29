import CriticalFK.F10LoopMonomial

/-! The weak loop equation is linear and holds for all odd polynomials. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

theorem loopKernel_exists_bound {f d : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (d u) u)
    (hc : ContinuousOn d (Icc (0 : ℝ) 1)) :
    ∃ M : ℝ, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |loopKernel f d u v| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨2 * M, loopKernel_bound_of_derivative h0 hd ?_⟩
  simpa only [Real.norm_eq_abs] using hM

theorem diskLoopResidual_smul (f d : ℝ → ℝ) (c : ℝ) :
    diskLoopResidual (fun u => c * f u) (fun u => c * d u) = c * diskLoopResidual f d := by
  have hK : loopKernel (fun u => c * f u) (fun u => c * d u) =
      fun u v => c * loopKernel f d u v := by
    funext u v; exact loopKernel_smul f d c u v
  simp only [diskLoopResidual, hK]
  rw [show (fun u => (1 - (Real.pi / 2) * u) * (c * f u)) =
    (fun u => c * ((1 - (Real.pi / 2) * u) * f u)) by funext u; ring,
    diskAverage_smul, doubleDiskAverage_smul]
  ring

theorem diskLoopResidual_sum {ι : Type*} (s : Finset ι) (f d : ι → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i)) (hd : ∀ i, Measurable (d i))
    (hb : ∀ i, ∃ M : ℝ, ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1,
      |loopKernel (f i) (d i) u v| ≤ M) :
    diskLoopResidual (fun u => ∑ i ∈ s, f i u) (fun u => ∑ i ∈ s, d i u) =
      ∑ i ∈ s, diskLoopResidual (f i) (d i) := by
  choose M hM using hb
  have hK : loopKernel (fun u => ∑ i ∈ s, f i u) (fun u => ∑ i ∈ s, d i u) =
      fun u v => ∑ i ∈ s, loopKernel (f i) (d i) u v := by
    funext u v; exact loopKernel_sum s f d u v
  simp only [diskLoopResidual, hK, Finset.mul_sum]
  rw [diskAverage_sum, doubleDiskAverage_sum s _ M
    (fun i _ => loopKernel_measurable (hf i).measurable (hd i)) (fun i _ => hM i)]
  · simp [Finset.sum_sub_distrib, Finset.mul_sum]
  · intro i _
    apply Continuous.intervalIntegrable
    exact diskDensity_continuous.mul ((continuous_const.sub (continuous_id.const_mul _)).mul (hf i))

theorem diskLoopResidual_oddPrimitive (p : Polynomial ℝ) :
    diskLoopResidual (oddPrimitive p) (fun u => p.eval (u ^ 2)) = 0 := by
  let c (i : ℕ) : ℝ := p.coeff i / (2 * i + 1)
  let f (i : ℕ) (u : ℝ) := c i * u ^ (2 * i + 1)
  let d (i : ℕ) (u : ℝ) := c i * ((2 * i + 1) * u ^ (2 * i))
  have he : oddPrimitive p = fun u => ∑ i ∈ p.support, f i u := by
    funext u
    unfold oddPrimitive
    apply Finset.sum_congr rfl
    intro i _
    dsimp [f, c]
    ring
  have he' : (fun u => p.eval (u ^ 2)) = fun u => ∑ i ∈ p.support, d i u := by
    funext u
    rw [Polynomial.eval_eq_sum]
    simp only [Polynomial.sum]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [d, c]
    rw [pow_mul]
    field_simp
  rw [he, he', diskLoopResidual_sum]
  · apply Finset.sum_eq_zero
    intro i _
    rw [show f i = fun u => c i * u ^ (2 * i + 1) from rfl,
      show d i = fun u => c i * ((2 * i + 1) * u ^ (2 * i)) from rfl,
      diskLoopResidual_smul, diskLoopResidual_odd_monomial, mul_zero]
  · intro i
    dsimp [f]
    fun_prop
  · intro i
    dsimp [d]
    fun_prop
  · intro i
    apply loopKernel_exists_bound
    · simp [f]
    · intro u _
      convert! (((hasDerivAt_id u).pow (2 * i + 1)).const_mul (c i)) using 1 <;>
        simp [f, d]
    · dsimp [d]
      fun_prop

end CriticalFK.F10
