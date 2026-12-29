import CriticalFK.P348Pair

/-! P1451: absolute continuity for functions with values in [0,1], uniformly in the function. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1451

theorem uniform_small {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [SigmaFinite ν] (h : μ ≪ ν)
    {ε : ℝ} (hε : 0 < ε) : ∃ q : ℝ, 0 < q ∧ ∀ f : X → ℝ≥0∞, Measurable f →
      ∫⁻ t, (1 - f t) ∂ν ≤ ENNReal.ofReal q → ∫⁻ t, (1 - f t) ∂μ ≤ ENNReal.ofReal ε := by
  have he : (0:ℝ) < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, H⟩ := P348.ac_eps h (ENNReal.ofReal_pos.2 he).ne'
  obtain ⟨d, hd, hdδ⟩ : ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d < δ := by
    obtain ⟨d, h0, h1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
    exact ⟨d, by exact_mod_cast h0, by rwa [ENNReal.ofReal_coe_nnreal]⟩
  refine ⟨ε / 2 * d, mul_pos he hd, fun f hf hq => ?_⟩
  have hg : Measurable fun t => 1 - f t := measurable_const.sub hf
  let S : Set X := {t | ENNReal.ofReal (ε / 2) ≤ 1 - f t}
  have hS : MeasurableSet S := measurableSet_le measurable_const hg
  have h1 : ν S < δ := by
    have h2 := (mul_meas_ge_le_lintegral (μ := ν) hg (ENNReal.ofReal (ε / 2))).trans hq
    rw [ENNReal.ofReal_mul he.le] at h2
    exact ((ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 he).ne' ENNReal.ofReal_ne_top).1 h2).trans_lt hdδ
  calc ∫⁻ t, (1 - f t) ∂μ ≤ ∫⁻ t, (ENNReal.ofReal (ε / 2) + S.indicator 1 t) ∂μ := lintegral_mono fun t => by
        by_cases ht : t ∈ S
        · simp only [indicator_of_mem ht, Pi.one_apply]
          exact tsub_le_self.trans le_add_self
        · simp only [indicator_of_notMem ht, add_zero]
          exact (not_le.1 ht).le
    _ = ENNReal.ofReal (ε / 2) + μ S := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_indicator_one hS]
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add_right (H S hS h1).le _
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add he.le he.le, add_halves]

end CriticalFK.P1451
#print axioms CriticalFK.P1451.uniform_small
