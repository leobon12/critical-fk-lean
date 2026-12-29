import CriticalFK.F04PairSemigroupLimit
import CriticalFK.F04MarkovIntegral

/-! # Generator limits in expectations against the past. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

lemma measurable_pair (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) :
    Measurable (pair t f) := by
  have h : Measurable (fun q : (ℝ × ℝ) × (ℝ × ℝ) => f (q.1 + q.2)) :=
    hm.comp (measurable_fst.add measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma pair_bound (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} {C : ℝ}
    (hC : ∀ z, |f z| ≤ C) (z : ℝ × ℝ) : |pair t f z| ≤ C := by
  simpa [pair, Measure.real] using
    (norm_integral_le_of_norm_le_const
      (μ := (cauchyMeasure 0 (cauchyTimeScale t)).prod (cauchyMeasure 0 (cauchyTimeScale t)))
      (f := fun u => f (z + u)) (C := C) (ae_of_all _ fun u => hC (z + u)))

theorem expected_generator_limit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Z : Ω → ℝ × ℝ} (hZ : Measurable Z) {W : Ω → ℝ} (hW : Measurable W)
    {B : ℝ} (hB : ∀ ω, |W ω| ≤ B) :
    Tendsto (fun t : ℝ≥0 => ∫ ω, W ω * ((pair t f (Z ω) - f (Z ω)) / (t : ℝ)) ∂μ)
      (𝓝[>] 0) (𝓝 (∫ ω, W ω * pairGenerator f (Z ω) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence
    (fun _ => B * (2 * ∫ u, envelope C K u))
  · exact Eventually.of_forall fun t =>
      (hW.mul ((((measurable_pair t hf.measurable).comp hZ).sub
        (hf.measurable.comp hZ)).div_const _)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hB ω) (pair_quotient_bound hf.measurable hC hK hL hR ht (Z ω))
        (abs_nonneg _) ((abs_nonneg _).trans (hB ω))
  · exact integrable_const _
  · exact ae_of_all _ fun ω => (pair_generator_limit hP hf hC hK hL hR (Z ω)).const_mul (W ω)

end CriticalFK.F04.Semigroup

namespace CriticalFK.F04.Markov
open Semigroup

theorem raw_weighted_generator_limit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    (s : ℝ≥0) {W : CadlagPath → ℝ} (hW : Measurable[𝓕 s] W)
    {B : ℝ} (hB : ∀ w, |W w| ≤ B) {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    {C K : ℝ} (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Tendsto (fun t : ℝ≥0 => ((∫ w, W w * f (z + w.val (s + t)) ∂P) -
      ∫ w, W w * f (z + w.val s) ∂P) / (t : ℝ)) (𝓝[>] 0)
      (𝓝 (∫ w, W w * pairGenerator f (z + w.val s) ∂P)) := by
  letI := hP.1
  have hmW : Measurable W := hW.mono (𝓕.le s) le_rfl
  have hmZ : Measurable (fun w : CadlagPath => z + w.val s) :=
    measurable_const.add ((measurable_pi_apply s).comp measurable_subtype_coe)
  have h := expected_generator_limit hP hf hC hK hL hR (μ := P) hmZ hmW hB
  apply h.congr'
  apply Eventually.of_forall
  intro t
  change (∫ w, W w * ((pair t f (z + w.val s) - f (z + w.val s)) / (t : ℝ)) ∂P) =
    ((∫ w, W w * f (z + w.val (s + t)) ∂P) - ∫ w, W w * f (z + w.val s) ∂P) / (t : ℝ)
  have hI0 : Integrable (fun w => W w * f (z + w.val s)) P :=
    bounded_integrable (hmW.mul (hf.measurable.comp hmZ)) (C := B * C) fun w => by
      rw [abs_mul]
      exact mul_le_mul (hB w) (hC _) (abs_nonneg _) ((abs_nonneg _).trans (hB w))
  have hIt : Integrable (fun w => W w * pair t f (z + w.val s)) P :=
    bounded_integrable (hmW.mul ((measurable_pair t hf.measurable).comp hmZ))
      (C := B * C) fun w => by
        rw [abs_mul]
        exact mul_le_mul (hB w) (pair_bound t hC _) (abs_nonneg _)
          ((abs_nonneg _).trans (hB w))
  simp_rw [← mul_div_assoc, mul_sub]
  rw [integral_div, integral_sub hIt hI0,
    ← raw_weighted_transition hP h𝓕 s t hW hB hf.measurable hC z]

#print axioms raw_weighted_generator_limit

end CriticalFK.F04.Markov
