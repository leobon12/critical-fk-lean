import CriticalFK.F14ReflectedDominator
import CriticalFK.F14ReflectedSeries
import CriticalFK.F14ReflectedIntegral
import CriticalFK.F10FloorIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace CriticalFK.F14
open Real Set Filter MeasureTheory F10
open scoped Topology

lemma floorReflectedLog_measurable (f : ℕ → ℝ) (N : ℕ) :
    Measurable (floorReflectedLog f N) := by
  have hf : Measurable f := measurable_of_countable f
  have hfloor : Measurable (fun t : ℝ => ⌊t * N⌋₊) :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact (measurable_const.mul (hf.comp hfloor)).mul
    (reflectedLog_measurable.comp
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hfloor).div_const _))

lemma floorReflectedLog_tendsto (f : ℕ → ℝ) (c : ℝ)
    (hasym : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / log n) * f n) atTop (𝓝 c))
    {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    Tendsto (fun N => floorReflectedLog f N t) atTop
      (𝓝 (c * (reflectedLog t / t ^ 2))) := by
  have hw := log_square_asymptotic_floor f c hasym ht
  have hx := (tendsto_nat_floor_mul_div_atTop ht.le).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hk := (reflectedLog_continuousAt ht.le ht1).tendsto.comp hx
  convert! hw.mul hk using 1 <;> ring

lemma integral_floorReflectedLog (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2))
    {N : ℕ} (hN : 0 < N) :
    (∫ t in Ioi (0 : ℝ), floorReflectedLog f N t) =
      ((N : ℝ) / log N) * ∑' n : ℕ, f n * reflectedLog ((n : ℝ) / N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hi := integral_floor_scaled_eq_tsum
    (fun n : ℕ => f n * reflectedLog ((n : ℝ) / N))
    (reflectedLog_series_summable f hf hC henv N) hn
  simp only [floorReflectedLog, floorScaledWeight, mul_assoc, integral_const_mul]
  rw [show (fun t : ℝ => f ⌊t * N⌋₊ * reflectedLog ((⌊t * N⌋₊ : ℝ) / N)) =
      (fun t : ℝ => f ⌊(N : ℝ) * t⌋₊ * reflectedLog ((⌊(N : ℝ) * t⌋₊ : ℝ) / N))
        from by funext t; rw [mul_comm t], hi]
  field_simp

/-- The logarithm's landing singularity is integrable uniformly over the
lattice mesh. The limiting reflected generator cancels exactly. -/
lemma reflected_log_generator_limit (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) (c : ℝ)
    (hasym : Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / log n) * f n) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) *
      ∑' n : ℕ, f n * reflectedLog ((n : ℝ) / N)) atTop (𝓝 0) := by
  obtain ⟨C, hC, henv⟩ := log_square_envelope f hf c hasym
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := floorReflectedLog f)
    (f := fun t => c * (reflectedLog t / t ^ 2))
    (reflectedLogDominator C)
    (Filter.Eventually.of_forall (fun N => (floorReflectedLog_measurable f N).aestronglyMeasurable))
    (by
      filter_upwards [eventually_ge_atTop 4] with N hN
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht ht1
      rw [Real.norm_eq_abs]
      exact floorReflectedLog_bound f hf hC.le henv hN ht ht1)
    (reflectedLogDominator_integrable C).integrableOn
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hne] with t ht ht1
      exact floorReflectedLog_tendsto f c hasym ht ht1)
  rw [integral_const_mul, reflectedLog_integral_zero, mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact integral_floorReflectedLog f hf hC.le henv hN

lemma raw_reflected_log_symmetric_limit :
    Tendsto (fun N : ℕ => ((N : ℝ) / log N) *
      ∑' n : ℕ, (F10.rawWeight (-(n : ℤ))).toReal * reflectedLog ((n : ℝ) / N))
      atTop (𝓝 0) :=
  reflected_log_generator_limit _ (fun _ => ENNReal.toReal_nonneg) _
    F10.rawWeight_negative_asymptotic_unshifted

end CriticalFK.F14
