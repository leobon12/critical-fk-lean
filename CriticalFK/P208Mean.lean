import CriticalFK.P208GaussianDerivative

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P208

/-- Differentiate the integrated characteristic identity before restricting
to penetration. A bounded Gaussian mixture has the asserted original mean. -/
theorem mean_eq_of_charGaussian_mixture_ae {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a v : Ω → ℝ}
    (ha : AEMeasurable a μ) (hv : AEMeasurable v μ) {K c V : ℝ}
    (haK : ∀ᵐ ω ∂μ, |a ω| ≤ K) (hv0 : ∀ᵐ ω ∂μ, 0 ≤ v ω)
    (hchar : ∀ t : ℝ, (∫ ω, charGaussian (t * a ω) (t ^ 2 * v ω) ∂μ) =
      charGaussian (t * c) (t ^ 2 * V)) : (∫ ω, a ω ∂μ) = c := by
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hlim : Tendsto (fun n : ℕ => ∫ ω,
      (charGaussian (ε n * a ω) ((ε n) ^ 2 * v ω)).im / ε n ∂μ) atTop
      (𝓝 (∫ ω, a ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K)
      (Eventually.of_forall fun n => ?_) ?_ (integrable_const _)
      (ae_of_all _ fun ω => charGaussian_im_div_tendsto _ _)
    · exact ((Complex.measurable_im.comp_aemeasurable (P201.charG_cont.measurable.comp_aemeasurable
        ((ha.const_mul _).prodMk (hv.const_mul _)))).div_const _).aestronglyMeasurable
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [haK, hv0] with ω hω hvω
      exact (charGaussian_im_div_bound hvω (hε n)).trans hω
  have hid : ∀ n : ℕ, (∫ ω,
      (charGaussian (ε n * a ω) ((ε n) ^ 2 * v ω)).im / ε n ∂μ) =
      (charGaussian (ε n * c) ((ε n) ^ 2 * V)).im / ε n := by
    intro n
    have hi : Integrable (fun ω => charGaussian (ε n * a ω) ((ε n) ^ 2 * v ω)) μ :=
      Integrable.of_bound (P201.charG_cont.measurable.comp_aemeasurable
        ((ha.const_mul _).prodMk (hv.const_mul _))).aestronglyMeasurable 1
        (hv0.mono fun ω hω => P201.norm_charG (mul_nonneg (sq_nonneg _) hω))
    have him := integral_im hi
    simp only [RCLike.im_eq_complex_im] at him
    rw [integral_div, him, hchar]
  simp only [hid] at hlim
  exact tendsto_nhds_unique hlim (charGaussian_im_div_tendsto c V)

/-- The earlier bounded form, retained for existing callers. The proof
actually needs no bound on the variance beyond nonnegativity. -/
theorem mean_eq_of_charGaussian_mixture {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a v : Ω → ℝ}
    (ha : Measurable a) (hv : Measurable v) {K c V : ℝ} (_hK : 1 ≤ K)
    (haK : ∀ ω, |a ω| ≤ K) (_hvK : ∀ ω, |v ω| ≤ K)
    (hv0 : ∀ ω, 0 ≤ v ω)
    (hchar : ∀ t : ℝ, (∫ ω, charGaussian (t * a ω) (t ^ 2 * v ω) ∂μ) =
      charGaussian (t * c) (t ^ 2 * V)) : (∫ ω, a ω ∂μ) = c :=
  mean_eq_of_charGaussian_mixture_ae ha.aemeasurable hv.aemeasurable
    (ae_of_all _ haK) (ae_of_all _ hv0) hchar

/-- An integrated mean cannot increase on a positive-mass event if it never
decreases. The event need not have been conditioned on or even be measurable. -/
theorem no_strict_increase_of_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} {c : ℝ}
    (hi : Integrable a μ) (hm : (∫ ω, a ω ∂μ) = c)
    (hge : ∀ᵐ ω ∂μ, c ≤ a ω) : ∀ᵐ ω ∂μ, a ω = c := by
  have hnonneg : 0 ≤ᵐ[μ] fun ω => a ω - c := hge.mono fun _ h => sub_nonneg.mpr h
  have hzero : (∫ ω, a ω - c ∂μ) = 0 := by
    rw [integral_sub hi (integrable_const c), hm]
    simp
  exact ((integral_eq_zero_iff_of_nonneg_ae hnonneg (hi.sub (integrable_const c))).mp
    hzero).mono fun _ h => sub_eq_zero.mp h

theorem no_strict_decrease_of_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} {c : ℝ}
    (hi : Integrable a μ) (hm : (∫ ω, a ω ∂μ) = c)
    (hle : ∀ᵐ ω ∂μ, a ω ≤ c) : ∀ᵐ ω ∂μ, a ω = c := by
  have he := no_strict_increase_of_mean hi.neg (c := -c)
    (by change (∫ ω, -a ω ∂μ) = -c; rw [integral_neg, hm])
    (hle.mono fun _ h => neg_le_neg h)
  exact he.mono fun _ h => neg_injective h

/-- The strict mean change on penetration is ruled out under the original
mixture law. No fresh Gaussian law after conditioning on penetration is used. -/
theorem no_penetration_of_one_sided_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Ω → ℝ} {c : ℝ}
    {E : Ω → Prop} (hi : Integrable a μ) (hm : (∫ ω, a ω ∂μ) = c)
    (hside : (∀ᵐ ω ∂μ, c ≤ a ω) ∨ (∀ᵐ ω ∂μ, a ω ≤ c))
    (hstrict : ∀ᵐ ω ∂μ, E ω → a ω ≠ c) : ∀ᵐ ω ∂μ, ¬ E ω := by
  have he : ∀ᵐ ω ∂μ, a ω = c := hside.elim
    (no_strict_increase_of_mean hi hm) (no_strict_decrease_of_mean hi hm)
  filter_upwards [he, hstrict] with ω he hs using fun hE => hs hE he

end CriticalFK.P208
