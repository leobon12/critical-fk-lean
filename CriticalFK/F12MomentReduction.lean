import CriticalFK.F12Tilt
import LQGMetric.Papers.DFGPS.P3_10Moment

/-!
# The tail-to-moment step in Lemma 2.4

This file does not prove the near-critical tail estimate. Its hypothesis
`UniformLocalAreaTails` states that remaining analytic input explicitly,
for the actual disk and cylinder area variables of `F12Definitions`.
The conclusion is the exact assertion frozen in `F12Statement`.
-/

noncomputable section
open MeasureTheory Set IGBlueprint MoT MoT.Anc
open scoped ENNReal

namespace CriticalFK.F12

/-- The available fixed-parameter estimate is uniform over the strip
location. Its constant may depend on `γ`; it does not prove Lemma 2.4. -/
theorem fixed_parameter_strip_moment {γ s : ℝ} (hγ : γ ∈ Ioo 0 2)
    (hs : s ∈ Ioc 0 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ x : ℝ,
      (∫⁻ h, normalizedStripMass γ x h ^ s ∂gaussField ⊤ latC) ≤ C := by
  obtain ⟨C, hC, h⟩ := S03A6B.plane_band hγ hs.1 hs.2
  have hd : (ENNReal.ofReal (areaDivisor γ) ^ s)⁻¹ < ⊤ :=
    ENNReal.inv_lt_top.2 (ENNReal.rpow_pos
      (ENNReal.ofReal_pos.2 (areaDivisor_pos hγ.2)) ENNReal.ofReal_ne_top)
  refine ⟨C * (ENNReal.ofReal (areaDivisor γ) ^ s)⁻¹,
    ENNReal.mul_lt_top hC hd, fun x => ?_⟩
  simp only [normalizedStripMass]
  simp_rw [ENNReal.div_rpow_of_nonneg _ _ hs.1.le, div_eq_mul_inv]
  rw [lintegral_mul_const' _ _ hd.ne]
  exact mul_le_mul' (h x) le_rfl

/-- A polynomial tail bound uniform in the parameter and the strip location.
This is a statement (a `Prop`), not a supplied hypothesis about the sphere. -/
def UniformLocalAreaTails : Prop :=
  ∃ a γ₀ C t₀ : ℝ, 0 < a ∧ γ₀ ∈ Ioo 0 2 ∧ 0 ≤ C ∧ 1 ≤ t₀ ∧
    ∀ γ ∈ Ioo γ₀ 2, ∀ t : ℝ, t₀ ≤ t →
      (gffLaw (ballW 0 1) (fun _ => 0))
        {h | ENNReal.ofReal t < normalizedDiskMass γ h} ≤
          ENNReal.ofReal (C * t ^ (-a)) ∧
      ∀ x : ℝ, (gaussField ⊤ latC)
        {h | ENNReal.ofReal t < normalizedStripMass γ x h} ≤
          ENNReal.ofReal (C * t ^ (-a))

theorem diskLaw_probability : IsProbabilityMeasure
    (gffLaw (ballW 0 1) (fun _ => 0)) :=
  Lib.N25_2.isProbabilityMeasure_gffLaw
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) (S03S2.zero_loc _)

/-- Integrating the uniform polynomial tails gives precisely Lemma 2.4.
The missing analytic input remains visible in the theorem name and hypothesis. -/
theorem uniform_positive_fractional_moment_of_tails (hT : UniformLocalAreaTails) :
    ∃ s γ₀ : ℝ, s ∈ Ioo 0 1 ∧ γ₀ ∈ Ioo 0 2 ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
        (∫⁻ h, normalizedDiskMass γ h ^ s
          ∂gffLaw (ballW 0 1) (fun _ => 0)) ≤ C ∧
        ∀ x : ℝ, (∫⁻ h, normalizedStripMass γ x h ^ s
          ∂gaussField ⊤ latC) ≤ C := by
  obtain ⟨a, γ₀, C, t₀, ha, hγ₀, hC, ht₀, hT⟩ := hT
  let s : ℝ := min (a / 2) (1 / 2)
  have hs : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsa : s < a := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine ⟨s, γ₀, ⟨hs, hs1⟩, hγ₀,
    ENNReal.ofReal (LQGMetric.DFGPS.momBd s a C t₀), ENNReal.ofReal_lt_top,
    fun γ hγ => ?_⟩
  have := diskLaw_probability
  exact ⟨LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ hs hsa hC ht₀
      (fun t ht => (hT γ hγ t ht).1),
    fun x => LQGMetric.DFGPS.lintegral_rpow_le_of_tail _ _ hs hsa hC ht₀
      (fun t ht => (hT γ hγ t ht).2 x)⟩

end CriticalFK.F12
