import CriticalFK.F04CauchySemigroup
import CriticalFK.F04ProcessFacts

/-! # Small-time continuity of the Cauchy semigroups.

The given raw càdlàg law supplies a common realization for dominated
convergence, including at the degenerate time-zero Cauchy measure.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

def pair (t : ℝ≥0) (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ u, f (z + u) ∂(cauchyMeasure 0 (cauchyTimeScale t)).prod
    (cauchyMeasure 0 (cauchyTimeScale t))

lemma cauchy_eq_raw {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (t : ℝ≥0) {f : ℝ → ℝ} (hm : Measurable f) (x : ℝ) :
    cauchy t f x = ∫ w, f (x + (w.val t).1) ∂P := by
  have h := (hP.2.2.2.2.1 t).integral_comp
    (f := fun u => f (x + u)) (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  exact h.symm

lemma pair_eq_raw {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) (z : ℝ × ℝ) :
    pair t f z = ∫ w, f (z + w.val t) ∂P := by
  have h := (raw_pair_marginal hP t).integral_comp
    (f := fun u => f (z + u)) (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  exact h.symm

theorem cauchy_small_time {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {x : ℝ} (hc : ContinuousAt f x) :
    Tendsto (fun t => cauchy t f x) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f x)) := by
  letI := hP.1
  simp_rw [cauchy_eq_raw hP _ hm x]
  have he : (∫ _ : CadlagPath, f x ∂P) = f x := by simp
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun t =>
      (hm.comp (measurable_const.add
        (((measurable_pi_apply t).comp measurable_subtype_coe).fst))).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun w => hC (x + (w.val t).1)
  · exact integrable_const C
  · filter_upwards [hP.2.1.zero] with w hw
    have hl := ((w.property.continuous_comp continuous_fst).isRightContinuous 0).tendsto
    have h : Tendsto (fun t => x + (w.val t).1) (𝓝[>] (0 : ℝ≥0)) (𝓝 x) := by
      simpa only [Function.comp_def, hw, add_zero] using tendsto_const_nhds.add hl
    exact hc.tendsto.comp h

theorem pair_small_time {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C)
    {z : ℝ × ℝ} (hc : ContinuousAt f z) :
    Tendsto (fun t => pair t f z) (𝓝[>] (0 : ℝ≥0)) (𝓝 (f z)) := by
  letI := hP.1
  simp_rw [pair_eq_raw hP _ hm z]
  have he : (∫ _ : CadlagPath, f z ∂P) = f z := by simp
  rw [← he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Eventually.of_forall fun t =>
      (hm.comp (measurable_const.add
        ((measurable_pi_apply t).comp measurable_subtype_coe))).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun w => hC (z + w.val t)
  · exact integrable_const C
  · filter_upwards [hP.2.1.zero, hP.2.2.1.zero] with w hL hR
    have hw : w.val 0 = 0 := Prod.ext hL hR
    have h : Tendsto (fun t => z + w.val t) (𝓝[>] (0 : ℝ≥0)) (𝓝 z) := by
      simpa only [hw, add_zero] using
        (tendsto_const_nhds (x := z)).add (w.property.isRightContinuous 0).tendsto
    exact hc.tendsto.comp h

#print axioms pair_small_time
#print axioms cauchy_small_time

end CriticalFK.F04.Semigroup
