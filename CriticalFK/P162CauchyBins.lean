import CriticalFK.P162Quantizer
import CriticalFK.P162LevyMeasure
import CriticalFK.P156Kernel

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P162

lemma cauchy_Ioc_limit {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    Tendsto (fun n => (cauchyMeasure 0 (F04.cauchyTimeScale (h n))).real (Ioc a b) / h n)
      atTop (𝓝 ((a⁻¹ - b⁻¹) / 2)) := by
  let f : ℝ → ℝ := (Ioc a b).indicator 1
  have hf : Measurable f := measurable_const.indicator measurableSet_Ioc
  have hb (u v : ℝ) : |f u| ≤ (min 1 (a ^ 2))⁻¹ * min 1 (u ^ 2) := by
    by_cases hu : u ∈ Ioc a b
    · rw [show f u = 1 from indicator_of_mem hu _, abs_one]
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have hsq : a ^ 2 ≤ u ^ 2 := by nlinarith [hu.1]
      simpa only [one_mul] using (min_le_min (le_refl (1 : ℝ)) hsq)
    · rw [show f u = 0 from indicator_of_notMem hu _, abs_zero]
      positivity
  have H := P156.half_limit hp h0 (ψ := fun _ p => f p.1)
    (fun _ => hf.comp measurable_fst) (fun _ => hb) (.of_forall fun u v => tendsto_const_nhds)
  have he n : (∫ ξ, f ξ.1 ∂P156.mu2 (h n)) =
      (cauchyMeasure 0 (F04.cauchyTimeScale (h n))).real (Ioc a b) := by
    change (∫ ξ, f ξ.1 ∂(P156.mu (h n)).prod (P156.mu (h n))) = _
    rw [integral_fun_fst]
    simp only [probReal_univ, one_smul]
    exact integral_indicator_one measurableSet_Ioc
  have he' : (∫ u, f u / (2 * u ^ 2)) = (a⁻¹ - b⁻¹) / 2 := by
    have hh : (fun u => f u / (2 * u ^ 2)) = (Ioc a b).indicator (fun u => 1 / (2 * u ^ 2)) := by
      funext u
      by_cases hu : u ∈ Ioc a b <;> simp [f, hu]
    rw [hh, integral_indicator measurableSet_Ioc, integral_Ioc_eq_integral_Ioo, cauchy_levy_interval ha hab]
  simpa only [he, he'] using H

lemma cauchy_orient_Ioc (h : ℝ≥0) (hh : 0 < h) (s : Bool) (a b : ℝ) :
    (cauchyMeasure 0 (F04.cauchyTimeScale h)).real {x | orient s x ∈ Ioc a b} =
      (cauchyMeasure 0 (F04.cauchyTimeScale h)).real (Ioc a b) := by
  cases s with
  | true => rfl
  | false =>
    let f : ℝ → ℝ := (Ioc a b).indicator 1
    have H := F04.Semigroup.integral_pdf_reflect h f
    rw [← F04.Semigroup.integral_density hh, ← F04.Semigroup.integral_density hh] at H
    have he : (fun x => f (-x)) = {x : ℝ | -x ∈ Ioc a b}.indicator 1 := by
      funext x
      dsimp only [f]
      by_cases hx : -x ∈ Ioc a b
      · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ {x : ℝ | -x ∈ Ioc a b} from hx)]; rfl
      · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ {x : ℝ | -x ∈ Ioc a b} from hx)]
    rw [he, integral_indicator_one (show MeasurableSet {x : ℝ | -x ∈ Ioc a b} from measurable_neg measurableSet_Ioc),
      show (∫ x, f x ∂cauchyMeasure 0 (F04.cauchyTimeScale h)) =
        (cauchyMeasure 0 (F04.cauchyTimeScale h)).real (Ioc a b) from
        integral_indicator_one measurableSet_Ioc] at H
    exact H

lemma cauchy_bin_limit {h : ℕ → ℝ≥0} (hp : ∀ n, 0 < h n)
    (h0 : Tendsto h atTop (𝓝 0)) {a : ℝ} (ha : 0 < a) {N : ℕ} (c : Bool × Fin N) :
    Tendsto (fun n => ((cauchyMeasure 0 (F04.cauchyTimeScale (h n))).map (binLabel a N)).real {some c} / h n)
      atTop (𝓝 (((a * (c.2.val + 1))⁻¹ - (a * (c.2.val + 2))⁻¹) / 2)) := by
  have he n : ((cauchyMeasure 0 (F04.cauchyTimeScale (h n))).map (binLabel a N)).real {some c} =
      (cauchyMeasure 0 (F04.cauchyTimeScale (h n))).real (Ioc (a * (c.2.val + 1)) (a * (c.2.val + 2))) := by
    rw [measureReal_def, Measure.map_apply (measurable_binLabel ha N) (measurableSet_singleton _)]
    change (cauchyMeasure 0 (F04.cauchyTimeScale (h n))).real {x | binLabel a N x = some c} = _
    simp only [binLabel_eq_some ha, binHit]
    exact cauchy_orient_Ioc _ (hp n) c.1 _ _
  simp only [he]
  exact cauchy_Ioc_limit hp h0 (by positivity) (by nlinarith)

end CriticalFK.P162
