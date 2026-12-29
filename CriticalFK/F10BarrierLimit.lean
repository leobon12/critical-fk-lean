import CriticalFK.F10BarrierDominator
import CriticalFK.F10FloorIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The discrete paired generator converges to its Cauchy integral. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

theorem floorBarrierIntegrand_measurable (f : ℕ → ℝ) (lambda : ℝ) (N : ℕ) :
    Measurable (floorBarrierIntegrand f lambda N) := by
  have hf : Measurable f := measurable_of_countable f
  have hfloor : Measurable (fun t : ℝ => ⌊t * N⌋₊) :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact (measurable_const.mul (hf.comp hfloor)).mul
    ((symmetricBarrierKernel_measurable lambda).comp (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hfloor).div_const _))

theorem floorBarrierIntegrand_tendsto (f : ℕ → ℝ) (lambda c : ℝ)
    (hasym : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f n) atTop (𝓝 c))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    Tendsto (fun N => floorBarrierIntegrand f lambda N t) atTop
      (𝓝 (c * (symmetricBarrierKernel lambda t / t ^ 2))) := by
  have hw := log_square_asymptotic_floor f c hasym ht
  have hx := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk := (symmetricBarrierKernel_continuousAt lambda ht ht1).tendsto.comp hx
  convert! hw.mul hk using 1 <;> ring

theorem symmetricBarrierKernel_summable (f : ℕ → ℝ) (hf : Summable f)
    (lambda : ℝ) (hl : 0 ≤ lambda) (N : ℕ) :
    Summable (fun n : ℕ => f n * symmetricBarrierKernel lambda ((n : ℝ) / N)) := by
  by_cases hN : N = 0
  · subst N
    simp
  have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  apply (summable_nat_add_iff (f := fun n : ℕ =>
    f n * symmetricBarrierKernel lambda ((n : ℝ) / N)) N).mp
  have hf' : Summable (fun n : ℕ => ‖f (n + N)‖ * 2) :=
    ((summable_nat_add_iff (f := fun n => ‖f n‖) N).mpr hf.norm).mul_right 2
  apply Summable.of_norm_bounded hf'
  intro n
  simp only [norm_mul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply symmetricBarrierKernel_far_bound hl
  apply (le_div_iff₀ hn).mpr
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem integral_floorBarrierIntegrand (f : ℕ → ℝ) (hf : Summable f)
    (lambda : ℝ) (hl : 0 ≤ lambda) {N : ℕ} (hN : 0 < N) :
    (∫ t in Ioi (0 : ℝ), floorBarrierIntegrand f lambda N t) =
      ((N : ℝ) / Real.log N) * ∑' n : ℕ, f n * symmetricBarrierKernel lambda ((n : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := integral_floor_scaled_eq_tsum
    (fun n : ℕ => f n * symmetricBarrierKernel lambda ((n : ℝ) / N))
    (symmetricBarrierKernel_summable f hf lambda hl N) hn
  simp only [floorBarrierIntegrand, floorScaledWeight, mul_assoc, integral_const_mul]
  rw [show (fun t : ℝ => f ⌊t * N⌋₊ * symmetricBarrierKernel lambda ((⌊t * N⌋₊ : ℝ) / N)) =
      (fun t : ℝ => f ⌊(N : ℝ) * t⌋₊ * symmetricBarrierKernel lambda ((⌊(N : ℝ) * t⌋₊ : ℝ) / N))
        from by funext t; rw [mul_comm t], hi]
  field_simp

theorem symmetric_barrier_generator_limit (f : ℕ → ℝ) (hf : Summable f)
    (hf0 : ∀ n, 0 ≤ f n) {lambda c : ℝ} (hl : 0 ≤ lambda) (hl1 : lambda < 1)
    (hasym : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) * f n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ((N : ℝ) / Real.log N) *
      ∑' n : ℕ, f n * symmetricBarrierKernel lambda ((n : ℝ) / N)) atTop
      (𝓝 (c * ∫ t in Ioi (0 : ℝ), symmetricBarrierKernel lambda t / t ^ 2)) := by
  obtain ⟨C, hC, henv⟩ := log_square_envelope f hf0 c hasym
  obtain ⟨K, hK, hquad⟩ := symmetricBarrierKernel_quadratic lambda
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := floorBarrierIntegrand f lambda)
    (f := fun t => c * (symmetricBarrierKernel lambda t / t ^ 2))
    (barrierDominator lambda C K)
    (Filter.Eventually.of_forall (fun N => (floorBarrierIntegrand_measurable f lambda N).aestronglyMeasurable))
    (by
      filter_upwards [eventually_ge_atTop 4] with N hN
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht ht1
      rw [Real.norm_eq_abs]
      exact floorBarrierIntegrand_bound f hf0 hC.le hK.le hl henv hquad hN ht ht1)
    (barrierDominator_integrable hl1 C K).integrableOn
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht ht1
      exact floorBarrierIntegrand_tendsto f lambda c hasym ht ht1)
  rw [integral_const_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact integral_floorBarrierIntegrand f hf lambda hl hN

end CriticalFK.F10
