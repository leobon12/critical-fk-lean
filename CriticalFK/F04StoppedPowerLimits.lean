import CriticalFK.F04PrincipalValueBridge
import CriticalFK.F04DynkinMartingale

/-! # Measurable stopped powers and convergence of their drift integrals. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization
open CriticalFK.F04.Semigroup

lemma measurable_pairGenerator {f : (ℝ × ℝ) → ℝ} (hf : Measurable f) :
    Measurable (pairGenerator f) := by
  have hL : Measurable (fun p : (ℝ × ℝ) × ℝ => leftDifference f p.1 p.2 / (4 * p.2 ^ 2)) := by
    unfold leftDifference secondDifference
    fun_prop
  have hR : Measurable (fun p : (ℝ × ℝ) × ℝ => rightDifference f p.1 p.2 / (4 * p.2 ^ 2)) := by
    unfold rightDifference secondDifference
    fun_prop
  exact hL.stronglyMeasurable.integral_prod_right'.measurable.add
    hR.stronglyMeasurable.integral_prod_right'.measurable

lemma measurable_variable_drift {g : (ℝ × ℝ) → ℝ} (hg : Measurable g)
    {τ : CadlagPath → ℝ≥0} (hτ : Measurable τ) (z : ℝ × ℝ) :
    Measurable (fun w => Markov.driftIntegral g z (τ w) w) := by
  let S : Set (CadlagPath × ℝ) := {p | p.2 ∈ Ioc 0 (τ p.1 : ℝ)}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd ((NNReal.continuous_coe.measurable.comp hτ).comp measurable_fst))
  have hm := (Markov.measurable_real_observable hg z).comp measurable_swap
  have he : (fun w => Markov.driftIntegral g z (τ w) w) =
      fun w => ∫ r, (Ioc 0 (τ w : ℝ)).indicator (fun r => g (z + w.val r.toNNReal)) r := by
    funext w
    rw [Markov.driftIntegral, intervalIntegral.integral_of_le (τ w).coe_nonneg,
      integral_indicator measurableSet_Ioc]
  rw [he]
  exact ((show StronglyMeasurable (Function.uncurry fun w r =>
    (Ioc 0 (τ w : ℝ)).indicator (fun r => g (z + w.val r.toNNReal)) r) from
      (hm.indicator hS).stronglyMeasurable).integral_prod_right (ν := volume)).measurable

lemma measurable_stopped_dynkin {f : (ℝ × ℝ) → ℝ} (hf : Measurable f)
    {τ : CadlagPath → ℝ≥0} (hτ : Measurable τ) (z : ℝ × ℝ) :
    Measurable (fun w => Markov.dynkin f z (τ w) w) :=
  (hf.comp (measurable_const.add (measurable_cadlag_evaluation.comp
    (measurable_id.prodMk hτ)))).sub
      (measurable_variable_drift (measurable_pairGenerator hf) hτ z)

lemma ae_interior_times {w : CadlagPath} {z : ℝ × ℝ} {a b : ℝ} {τ : ℝ≥0}
    (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    ∀ᵐ r : ℝ, r ∈ uIoc (0 : ℝ) (τ : ℝ) →
      z + w.val r.toNNReal ∈ Icc a b ×ˢ Icc a b := by
  have hn : ∀ᵐ r : ℝ, r ≠ (τ : ℝ) := by
    simp only [ae_iff, not_not, setOf_eq_eq_singleton, measure_singleton]
  filter_upwards [hn] with r hr hmem
  rw [uIoc_of_le τ.coe_nonneg] at hmem
  have hlt : r < (τ : ℝ) := lt_of_le_of_ne hmem.2 hr
  have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hmem.1.le
  apply hp
  exact_mod_cast (show (r.toNNReal : ℝ) < (τ : ℝ) by rwa [hcoe])

theorem drift_powerApprox_tendsto (k : ℕ) {a b : ℝ} (ha : 0 < a)
    {w : CadlagPath} {z : ℝ × ℝ} {τ : ℝ≥0}
    (hp : ∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) :
    Tendsto (fun n => Markov.driftIntegral (pairGenerator (powerApprox k n)) z τ w)
      atTop (𝓝 (Markov.driftIntegral (pairGenerator (killedPower k)) z τ w)) := by
  obtain ⟨B, hB⟩ := powerApprox_generator_uniform_bound k ha b
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · exact .of_forall fun n =>
      ((Markov.measurable_real_observable (continuous_powerApprox_generator k n).measurable z).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict
  · filter_upwards [hB] with n hn
    filter_upwards [ae_interior_times hp] with r hr hmem
    exact hn _ (hr hmem)
  · exact intervalIntegrable_const
  · filter_upwards [ae_interior_times hp] with r hr hmem
    have hb := hr hmem
    exact tendsto_powerApprox_pairGenerator k ⟨ha.trans_le hb.1.1, ha.trans_le hb.2.1⟩

theorem drift_powerApprox_uniform_bound (k : ℕ) {a b : ℝ} (ha : 0 < a) (T : ℝ≥0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ (w : CadlagPath) (z : ℝ × ℝ) (τ : ℝ≥0),
      τ ≤ T → (∀ t < τ, z + w.val t ∈ Icc a b ×ˢ Icc a b) →
      |Markov.driftIntegral (pairGenerator (powerApprox k n)) z τ w| ≤ B := by
  obtain ⟨B₀, hB⟩ := powerApprox_generator_uniform_bound k ha b
  let B := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right _ _
  refine ⟨B * T, mul_nonneg hB0 T.coe_nonneg, ?_⟩
  filter_upwards [hB] with n hn
  intro w z τ ht hp
  have he : ∀ᵐ r : ℝ, r ∈ uIoc (0 : ℝ) (τ : ℝ) →
      ‖pairGenerator (powerApprox k n) (z + w.val r.toNNReal)‖ ≤ B := by
    filter_upwards [ae_interior_times hp] with r hr hmem
    exact (hn _ (hr hmem)).trans (le_max_left _ _)
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const_ae he
  have hh' : |Markov.driftIntegral (pairGenerator (powerApprox k n)) z τ w| ≤ B * τ := by
    simpa only [Markov.driftIntegral, Real.norm_eq_abs, sub_zero, abs_of_nonneg τ.coe_nonneg] using hh
  exact hh'.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hB0)

#print axioms measurable_stopped_dynkin
#print axioms drift_powerApprox_tendsto
#print axioms drift_powerApprox_uniform_bound

end CriticalFK.F04.Localization
