import CriticalFK.P44TiltRaw

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P44

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The error of the normalizing constant is bounded by the L¹ error. -/
theorem mean_error_le {f : Ω → ℝ} (hi : Integrable f P) :
    |(∫ ω, f ω ∂P) - 1| ≤ ∫ ω, |f ω - 1| ∂P := by
  have h := norm_integral_le_integral_norm (fun ω => f ω - 1) (μ := P)
  simpa [integral_sub hi (integrable_const 1), Real.norm_eq_abs] using h

/-- Normalization costs at most twice the raw error divided by the mean. -/
theorem normalized_error_le {f : Ω → ℝ} (hi : Integrable f P)
    (hc : 0 < ∫ ω, f ω ∂P) :
    (∫ ω, |f ω / (∫ x, f x ∂P) - 1| ∂P) ≤
      2 * (∫ ω, |f ω - 1| ∂P) / (∫ x, f x ∂P) := by
  let c := ∫ x, f x ∂P
  have hb (ω : Ω) : |f ω / c - 1| ≤ (|f ω - 1| + |c - 1|) / c := by
    rw [div_sub_one hc.ne', abs_div, abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    calc |f ω - c| = |(f ω - 1) - (c - 1)| := by congr 1; ring
         _ ≤ |f ω - 1| + |c - 1| := abs_sub _ _
  have h := integral_mono ((hi.div_const c).sub (integrable_const 1)).abs
    (((hi.sub (integrable_const 1)).abs.add (integrable_const |c - 1|)).div_const c) hb
  change (∫ ω, |f ω / c - 1| ∂P) ≤ _
  refine h.trans ?_
  change (∫ ω, (|f ω - 1| + |c - 1|) / c ∂P) ≤ _
  rw [integral_div]
  rw [integral_add (f := fun ω => |f ω - 1|) (g := fun _ => |c - 1|)
    (hi.sub (integrable_const 1)).abs (integrable_const _)]
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
  apply div_le_div_of_nonneg_right _ hc.le
  have := mean_error_le hi
  dsimp [c]
  linarith

/-- A positive integrable density has positive mean. -/
theorem mean_pos {f : Ω → ℝ} (hi : Integrable f P) (hp : ∀ᵐ ω ∂P, 0 < f ω) :
    0 < ∫ ω, f ω ∂P := by
  apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le) hi).2
  have hset : Function.support f =ᵐ[P] univ := hp.mono fun ω h => by simp [h.ne']
  rw [measure_congr hset, measure_univ]
  exact zero_lt_one

/-- The normalized real power agrees with the ENNReal density in `powerBias`. -/
theorem powerBias_eq {X : Ω → ℝ} {p : ℝ}
    (hi : Integrable (fun ω => X ω ^ p) P) (hp : ∀ᵐ ω ∂P, 0 < X ω) :
    S01.powerBias P X p = P.withDensity
      (fun ω => ENNReal.ofReal (X ω ^ p / (∫ x, X x ^ p ∂P))) := by
  have h0 := hp.mono fun ω h => (Real.rpow_pos_of_pos h p).le
  have hc := mean_pos hi (hp.mono fun ω h => Real.rpow_pos_of_pos h p)
  unfold S01.powerBias
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0]
  congr 1
  funext ω
  rw [ENNReal.ofReal_div_of_pos hc]

/-- Integrable positive power tilts are probability measures. -/
theorem powerBias_probability {X : Ω → ℝ} {p : ℝ}
    (hi : Integrable (fun ω => X ω ^ p) P) (hp : ∀ᵐ ω ∂P, 0 < X ω) :
    IsProbabilityMeasure (S01.powerBias P X p) := by
  have hc := mean_pos hi (hp.mono fun ω h => Real.rpow_pos_of_pos h p)
  rw [powerBias_eq hi hp]
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _) (hp.mono fun ω h =>
      (div_pos (Real.rpow_pos_of_pos h p) hc).le), integral_div, div_self hc.ne']
  simp

/-- An L¹ estimate controls all measurable events simultaneously. -/
theorem variation_withDensity_le {f : Ω → ℝ} (hi : Integrable f P)
    (h0 : ∀ᵐ ω ∂P, 0 ≤ f ω) :
    S01.variationDistance (P.withDensity (fun ω => ENNReal.ofReal (f ω))) P ≤
      ENNReal.ofReal (∫ ω, |f ω - 1| ∂P) := by
  apply iSup_le fun A => iSup_le fun hA => ?_
  rw [withDensity_apply _ hA, ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (ae_restrict_of_ae h0)]
  have hP : P A = ENNReal.ofReal (∫ _ in A, (1 : ℝ) ∂P) := by simp
  rw [hP, ENNReal.edist_le_iff_le_add_right]
  have hdiff : |(∫ ω in A, f ω ∂P) - (∫ _ in A, (1 : ℝ) ∂P)| ≤
      ∫ ω, |f ω - 1| ∂P := by
    calc
      _ = |∫ ω in A, f ω - 1 ∂P| := by rw [integral_sub hi.integrableOn (integrable_const 1)]
      _ ≤ ∫ ω in A, |f ω - 1| ∂P := by
        simpa [Real.norm_eq_abs] using
          (norm_integral_le_integral_norm (fun ω => f ω - 1) (μ := P.restrict A))
      _ ≤ _ := setIntegral_le_integral (hi.sub (integrable_const 1)).abs
        (Filter.Eventually.of_forall fun _ => abs_nonneg _)
  have hn : 0 ≤ ∫ ω, |f ω - 1| ∂P := integral_nonneg fun _ => abs_nonneg _
  have hf : 0 ≤ ∫ ω in A, f ω ∂P := integral_nonneg_of_ae (ae_restrict_of_ae h0)
  have h1 : 0 ≤ ∫ _ in A, (1 : ℝ) ∂P := integral_nonneg fun _ => zero_le_one
  constructor
  · rw [← ENNReal.ofReal_add h1 hn]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hdiff).2])
  · rw [← ENNReal.ofReal_add hf hn]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp hdiff).1])

end CriticalFK.P44
