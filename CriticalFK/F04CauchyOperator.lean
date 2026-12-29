import CriticalFK.F04SemigroupContinuity
import Mathlib.MeasureTheory.Integral.Prod

/-! # Elementary bounded-function properties of the Cauchy operators. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

lemma bounded_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ hC)

lemma cauchy_bound (t : ℝ≥0) {f : ℝ → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    |cauchy t f x| ≤ C := by
  simpa [cauchy, Measure.real] using
    (norm_integral_le_of_norm_le_const (μ := cauchyMeasure 0 (cauchyTimeScale t))
      (f := fun u => f (x + u)) (C := C) (ae_of_all _ fun u => hC (x + u)))

lemma measurable_cauchy (t : ℝ≥0) {f : ℝ → ℝ} (hm : Measurable f) :
    Measurable (cauchy t f) := by
  have h : Measurable (fun p : ℝ × ℝ => f (p.1 + p.2)) :=
    hm.comp (measurable_fst.add measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma cauchy_sub (t : ℝ≥0) {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (x : ℝ) :
    cauchy t (fun y => f y - g y) x = cauchy t f x - cauchy t g x := by
  apply integral_sub
  · exact bounded_integrable (hf.comp (measurable_const.add measurable_id)) fun u => hC (x + u)
  · exact bounded_integrable (hg.comp (measurable_const.add measurable_id)) fun u => hD (x + u)

lemma cauchy_const (t : ℝ≥0) (c x : ℝ) : cauchy t (fun _ => c) x = c := by
  simp [cauchy]

lemma cauchy_div_const (t : ℝ≥0) (f : ℝ → ℝ) (c x : ℝ) :
    cauchy t (fun y => f y / c) x = cauchy t f x / c := integral_div c _

lemma cauchy_difference_bound (t : ℝ≥0) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {C D ε : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |g x| ≤ D) (he : ∀ x, |f x - g x| ≤ ε) (x : ℝ) :
    |cauchy t f x - cauchy t g x| ≤ ε := by
  rw [← cauchy_sub t hf hg hC hD]
  exact cauchy_bound t he x

lemma measurable_left_cauchy (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) (x : ℝ) :
    Measurable (fun y => cauchy t (fun v => f (v, y)) x) := by
  have h : Measurable (fun p : ℝ × ℝ => f (x + p.2, p.1)) :=
    hm.comp ((measurable_const.add measurable_snd).prodMk measurable_fst)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem pair_iterated (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (z : ℝ × ℝ) :
    pair t f z = cauchy t (fun y => cauchy t (fun x => f (x, y)) z.1) z.2 := by
  exact integral_prod_symm (fun u => f (z + u))
    (bounded_integrable (hm.comp (measurable_const.add measurable_id)) fun u => hC (z + u))

#print axioms pair_iterated

end CriticalFK.F04.Semigroup
