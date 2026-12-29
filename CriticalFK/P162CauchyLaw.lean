import CriticalFK.P162Adapters
import CriticalFK.F04RawCauchy
import CriticalFK.F04ProcessFacts

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162
open S08

lemma rawCauchy_spec : S07.IsRawCauchyLaw S07.rawCauchyLaw := by
  have H : ∃ P : Measure S07.RawPath, S07.IsRawCauchyLaw P := F04.raw_cauchy_exists
  simpa only [S07.rawCauchyLaw, dite_eq_left H] using H.choose_spec

lemma rawVector_probability : IsProbabilityMeasure rawVectorLaw := by
  let _ := rawCauchy_spec.1
  change IsProbabilityMeasure (S07.rawCauchyLaw.map vectorVersion)
  infer_instance

lemma rawLimit_probability (z : ℝ × ℝ) : IsProbabilityMeasure (rawLimitLaw z) := by
  let _ := rawVector_probability
  change IsProbabilityMeasure (rawVectorLaw.map (translateVector z))
  infer_instance

lemma measurable_vectorEval (t : ℝ≥0) : Measurable (fun p : VectorPath => vectorEval p t) := by
  have hc : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => (x 0, x 1)) := by fun_prop
  exact hc.measurable.comp (GMCTilings.CadlagPath.measurable_eval t)

/-- Characteristic function in the paper's normalization, including time zero. -/
lemma rawVector_characteristic (t : ℝ≥0) (θ : ℝ × ℝ) :
    (∫ w, Complex.exp (Complex.I * (θ.1 * (w t 0) + θ.2 * (w t 1) : ℝ))
      ∂rawVectorLaw) =
      Complex.exp (-(Real.pi / 2 * (t : ℝ) * (|θ.1| + |θ.2|)) : ℂ) := by
  let phase : ℝ → ℝ → ℂ := fun u x => Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)
  have hm (u : ℝ) : Measurable (phase u) := by dsimp [phase]; fun_prop
  have hc (u : ℝ) : (∫ x, phase u x ∂cauchyMeasure 0 (F04.cauchyTimeScale t)) =
      Complex.exp (-((F04.cauchyTimeScale t * |u| : ℝ) : ℂ)) := by
    simpa only [charFun_apply_real, phase, Complex.ofReal_mul] using
      F04.cauchy_characteristic (F04.cauchyTimeScale t) u
  have he (w : VectorPath) :
      Complex.exp (Complex.I * (θ.1 * (w t 0) + θ.2 * (w t 1) : ℝ)) =
        phase θ.1 (vectorEval w t).1 * phase θ.2 (vectorEval w t).2 := by
    dsimp [phase, vectorEval]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [he]
  have hm' : Measurable (fun w : VectorPath =>
      phase θ.1 (vectorEval w t).1 * phase θ.2 (vectorEval w t).2) :=
    ((hm θ.1).comp (measurable_vectorEval t).fst).mul
      ((hm θ.2).comp (measurable_vectorEval t).snd)
  rw [rawVectorLaw, integral_map measurable_vectorVersion.aemeasurable
    hm'.aestronglyMeasurable]
  simp_rw [vectorVersion_eval]
  have h := (F04.raw_pair_marginal rawCauchy_spec t).integral_comp
    (f := fun x : ℝ × ℝ => phase θ.1 x.1 * phase θ.2 x.2)
    (((hm θ.1).comp measurable_fst).mul ((hm θ.2).comp measurable_snd)).aestronglyMeasurable
  simp only [Function.comp_def] at h
  rw [h, integral_prod_mul, hc, hc, ← Complex.exp_add]
  congr 1
  change -(((Real.pi / 2 * (t : ℝ)) * |θ.1| : ℝ) : ℂ) +
    -(((Real.pi / 2 * (t : ℝ)) * |θ.2| : ℝ) : ℂ) = _
  push_cast
  ring

end CriticalFK.P162
