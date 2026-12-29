import CriticalFK.F04LocalizedDynkin

/-! # Integrability and bounds for time integrals before compact exit. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup CriticalFK.F04.Markov

theorem killed_generator_local_bound (k : ℕ) {a b : ℝ} (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ Icc a b ×ˢ Icc a b, |pairGenerator (killedPower k) z| ≤ B := by
  obtain ⟨B, hB⟩ := powerApprox_generator_uniform_bound k ha b
  refine ⟨max B 0, le_max_right _ _, fun z hz => ?_⟩
  apply le_of_tendsto ((tendsto_powerApprox_pairGenerator k
    ⟨ha.trans_le hz.1.1, ha.trans_le hz.2.1⟩).abs)
  exact hB.mono fun n hn => (hn z hz).trans (le_max_left _ _)

lemma intervalIntegrable_before_box {g : (ℝ × ℝ) → ℝ} (hg : Measurable g) {a b B : ℝ}
    (hB : ∀ q ∈ Icc a b ×ˢ Icc a b, |g q| ≤ B)
    {w : CadlagPath} {z : ℝ × ℝ} {τ : ℝ≥0}
    (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    IntervalIntegrable (fun r : ℝ => g (z + w.val r.toNNReal)) volume 0 (τ : ℝ) := by
  rw [intervalIntegrable_iff]
  haveI : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (τ : ℝ))) := by
    rw [uIoc_of_le τ.coe_nonneg]
    infer_instance
  apply (integrable_const B).mono'
    (((measurable_real_observable hg z).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict)
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  filter_upwards [ae_interior_times hp] with r hr hmem
  exact hB _ (hr hmem)

lemma driftIntegral_before_box_bound {g : (ℝ × ℝ) → ℝ} {a b B : ℝ}
    (hB : ∀ q ∈ Icc a b ×ˢ Icc a b, |g q| ≤ B)
    {w : CadlagPath} {z : ℝ × ℝ} {τ : ℝ≥0}
    (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    |driftIntegral g z τ w| ≤ B * τ := by
  have he : ∀ᵐ r : ℝ, r ∈ uIoc (0 : ℝ) (τ : ℝ) →
      ‖g (z + w.val r.toNNReal)‖ ≤ B := by
    filter_upwards [ae_interior_times hp] with r hr hmem
    exact hB _ (hr hmem)
  simpa only [driftIntegral, Real.norm_eq_abs, sub_zero, abs_of_nonneg τ.coe_nonneg] using
    intervalIntegral.norm_integral_le_of_norm_le_const_ae he

theorem integrable_boxExit_drift {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {g : (ℝ × ℝ) → ℝ} (hg : Measurable g) {a b B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ q ∈ Icc a b ×ˢ Icc a b, |g q| ≤ B) (z : ℝ × ℝ) (T : ℝ≥0) :
    Integrable (fun w => driftIntegral g z (boxExit z a b T w) w) P := by
  letI := hP.1
  apply bounded_integrable (measurable_variable_drift hg
    (measurable_boxExit (Markov.raw_increment_filtration hP) z a b T) z)
  intro w
  exact (driftIntegral_before_box_bound hB (fun t ht => boxExit_before z a b T w ht)).trans
    (mul_le_mul_of_nonneg_left (by exact_mod_cast boxExit_le z a b T w) hB0)

lemma killedPower_on_box_bound (k : ℕ) {a b : ℝ} (ha : 0 < a)
    {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b) : |killedPower k z| ≤ (a ^ k)⁻¹ := by
  rw [abs_of_nonneg (killedPower_nonneg k z)]
  exact killedPower_bound k ha (Or.inl hz.1.1)

#print axioms killed_generator_local_bound
#print axioms integrable_boxExit_drift

end CriticalFK.F04.Localization
