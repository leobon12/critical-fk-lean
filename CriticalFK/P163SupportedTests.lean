import CriticalFK.P163PathWeights
import CriticalFK.P163CornerDensity
import CriticalFK.P163WeightedObservations
import CriticalFK.P163Boxes

/-! Convergence for bounded observations vanishing outside a positive compact
prefix. This version permits several earlier deterministic cut observations. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08
attribute [local instance] vectorMetric

lemma integral_density_supported {E : Type*} [MeasurableSpace E]
    {μ ν : Measure E} {d : E → ℝ≥0∞} {F : E → ℝ}
    (hF : Measurable F) (hd : Measurable d) (hdt : ∀ x, d x < ⊤)
    (he : μ.restrict {x | F x ≠ 0} = (ν.restrict {x | F x ≠ 0}).withDensity d) :
    (∫ x, F x ∂μ) = ∫ x, (d x).toReal * F x ∂ν := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := {x | F x ≠ 0}) (fun x hx => not_not.mp hx), he]
  rw [integral_withDensity_eq_integral_toReal_smul hd (Eventually.of_forall hdt)]
  simp only [smul_eq_mul]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  simp only [mem_setOf_eq, not_not] at hx
  simp [hx]

theorem supported_test_limit (h1 : S08.E5_1) (h2 : S08.L5_10e) (h3 : S07.L5_1)
    {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} (hs : ConvergingStarts P b z)
    {h : ℝ≥0} {δ M B : ℝ} (hδ : 0 < δ) (hM : δ < M)
    {F : ℕ → VectorPath → ℝ} {G : VectorPath → ℝ}
    (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hb : ∀ n x, ‖F n x‖ ≤ B)
    (hFs : ∀ n x, F n x ≠ 0 → CompactSurvival h δ M x)
    (hGs : ∀ x, G x ≠ 0 → CompactSurvival h δ M x)
    (hconv : ∀ᵐ x ∂(rawLimitLaw z).map (stopVector h),
      ∀ y : ℕ → VectorPath, Tendsto y atTop (𝓝 x) →
        Tendsto (fun n => F n (y n)) atTop (𝓝 (G x))) :
    Tendsto (fun n => ∫ x, F n x ∂peelingPathLaw (P n) (b n) h) atTop
      (𝓝 (∫ x, G x ∂cornerPrefixLaw z h)) := by
  have hz : z ∈ F04.positiveQuadrant := ⟨hs.2.2.1, hs.2.2.2.1⟩
  let μ : ℕ → Measure VectorPath := fun n =>
    (rawWordLaw S03.cStar S03.f S03.gTilde ⌊F05.peelingTime (P n) * (h : ℝ)⌋₊).map
      (scaledWordPath (P n) (scaledStart (P n) (b n)))
  let ν : Measure VectorPath := (rawLimitLaw z).map (stopVector h)
  let := h2.1
  let := rawLimit_probability h3 z
  have hμ : ∀ n, IsProbabilityMeasure (μ n) := by
    intro n
    dsimp [μ]
    rw [raw_prefix_law h2 (hs.1 n)]
    infer_instance
  let := hμ
  have hν : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let := hν
  have hw : S03.WeakLimit μ ν := raw_stopped_weak h2 h3 hs.1 hs.2.1
    (hs.2.2.2.2.1.prodMk_nhds hs.2.2.2.2.2) h
  have hn : ∀ n, (∫ x, F n x ∂peelingPathLaw (P n) (b n) h) =
      ∫ x, (pathLikelihood (P n) (b n) h x).toReal * F n x ∂μ n := by
    intro n
    exact integral_density_supported (hF n) (measurable_pathLikelihood _ _ _)
      (fun _ => ENNReal.ofReal_lt_top)
      (peelingPath_density h1 (hs.1 n) (b n) h hδ
        (measurableSet_eq_fun (hF n) measurable_const).compl (fun x hx => hFs n x hx))
  have hg : (∫ x, G x ∂cornerPrefixLaw z h) =
      ∫ x, (cornerPathDensity z h x).toReal * G x ∂ν :=
    integral_density_supported hG (measurable_cornerPathDensity _ _)
      (fun _ => ENNReal.ofReal_lt_top)
      (cornerPrefix_density h3 hz hδ (measurableSet_eq_fun hG measurable_const).compl
        (fun x hx => hGs x hx))
  simp only [hn, hg]
  obtain ⟨C, hC, hbC⟩ := path_likelihood_bound h2 hs (h := h) hδ hM
  apply weighted_observation_limit hw
    (fun n => (measurable_pathLikelihood (P n) (b n) h).ennreal_toReal) hF
    (measurable_cornerPathDensity z h).ennreal_toReal hG
    (fun _ _ => ENNReal.toReal_nonneg) hC.le hb
    (hbC.mono fun n hn x hx => hn x (hFs n x hx))
  filter_upwards [hconv, rawStopped_ae_eval_continuous h3 z h] with x hx he
  intro y hy
  refine ⟨hx y hy, fun hx0 => ?_⟩
  have hbox := hGs x hx0
  have hl : 0 < x h 0 := hδ.trans_le (hbox h le_rfl 0).1
  have hr : 0 < x h 1 := hδ.trans_le (hbox h le_rfl 1).1
  simpa only [cornerPathDensity, ENNReal.toReal_ofReal (sq_nonneg _)] using
    path_likelihood_limit h2 hs (he.tendsto.comp hy) hl hr

#print axioms supported_test_limit
end CriticalFK.P163
