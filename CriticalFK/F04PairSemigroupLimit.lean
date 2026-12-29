import CriticalFK.F04PairGenerator
import CriticalFK.F04CauchyOperator

/-! # The infinitesimal generator of the independent pair is the sum.

Uniform one-coordinate estimates control the mixed part. This argument does
not assume a generator identity for the two-dimensional process.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

def leftQuotient (t : ℝ≥0) (f : (ℝ × ℝ) → ℝ) (z : ℝ × ℝ) : ℝ :=
  (cauchy t (fun x => f (x, z.2)) z.1 - f z) / (t : ℝ)

lemma measurable_leftQuotient (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) (x : ℝ) :
    Measurable (fun y => leftQuotient t f (x, y)) := by
  exact ((measurable_left_cauchy t hm x).sub
    (hm.comp (measurable_const.prodMk measurable_id))).div_const _

lemma leftQuotient_bound {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ) :
    |leftQuotient t f z| ≤ ∫ u, envelope C K u :=
  difference_quotient_bound (hm.comp (measurable_id.prodMk measurable_const))
    (fun x => hC (x, z.2)) hK (fun x u => hq (x, z.2) u) ht z.1

lemma leftQuotient_error {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ) :
    |leftQuotient t f z - leftGenerator f z| ≤ KernelLimit.errorBound (envelope C K) t :=
  uniform_generator_error (hm.comp (measurable_id.prodMk measurable_const))
    (fun x => hC (x, z.2)) hK (fun x u => hq (x, z.2) u) ht z.1

theorem pair_quotient_split (t : ℝ≥0) {f : (ℝ × ℝ) → ℝ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ z, |f z| ≤ C) (z : ℝ × ℝ) :
    (pair t f z - f z) / (t : ℝ) =
      cauchy t (fun y => leftQuotient t f (z.1, y)) z.2 +
        (cauchy t (fun y => f (z.1, y)) z.2 - f z) / (t : ℝ) := by
  have hg : Measurable (fun y => f (z.1, y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  simp only [leftQuotient]
  rw [cauchy_div_const, cauchy_sub t (measurable_left_cauchy t hm z.1)
    hg
    (fun y => cauchy_bound t (fun x => hC (x, y)) z.1) (fun y => hC (z.1, y)),
    ← pair_iterated t hm hC z]
  ring

theorem averaged_leftQuotient_limit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Tendsto (fun t => cauchy t (fun y => leftQuotient t f (z.1, y)) z.2)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 (leftGenerator f z)) := by
  let g : ℝ → ℝ := fun y => leftGenerator f (z.1, y)
  have hg : Continuous g := (continuous_leftGenerator hf hC hK hq).comp
    (continuous_const.prodMk continuous_id)
  have hb : ∀ y, |g y| ≤ ∫ u, envelope C K u :=
    fun y => leftGenerator_bound hf.measurable hC hK hq (z.1, y)
  have hs := cauchy_small_time hP hg.measurable hb (hg.continuousAt (x := z.2))
  have he : Tendsto (fun t =>
      cauchy t (fun y => leftQuotient t f (z.1, y)) z.2 - cauchy t g z.2)
      (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
    apply squeeze_zero_norm' (a := KernelLimit.errorBound (envelope C K))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact cauchy_difference_bound t (measurable_leftQuotient t hf.measurable z.1)
        hg.measurable (fun y => leftQuotient_bound hf.measurable hC hK hq ht (z.1, y)) hb
        (fun y => leftQuotient_error hf.measurable hC hK hq ht (z.1, y)) z.2
    · exact KernelLimit.errorBound_limit (integrable_envelope C K)
  simpa only [sub_add_cancel, zero_add] using he.add hs

theorem pair_generator_limit {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {f : (ℝ × ℝ) → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    Tendsto (fun t : ℝ≥0 => (pair t f z - f z) / (t : ℝ))
      (𝓝[>] 0) (𝓝 (pairGenerator f z)) := by
  have hm : Measurable (fun y => f (z.1, y)) := hf.measurable.comp
    (measurable_const.prodMk measurable_id)
  have hi := integrable_quotient hm (fun y => hC (z.1, y)) hK
    (fun y u => hR (z.1, y) u) z.2
  have hr := generator_limit hm (fun y => hC (z.1, y)) z.2 hi
  have hl := averaged_leftQuotient_limit hP hf hC hK hL z
  apply (hl.add hr).congr'
  exact Eventually.of_forall fun t => (pair_quotient_split t hf.measurable hC z).symm

theorem pair_quotient_bound {f : (ℝ × ℝ) → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2)
    {t : ℝ≥0} (ht : 0 < t) (z : ℝ × ℝ) :
    |(pair t f z - f z) / (t : ℝ)| ≤ 2 * ∫ u, envelope C K u := by
  rw [pair_quotient_split t hm hC z]
  have hl := cauchy_bound t (fun y => leftQuotient_bound hm hC hK hL ht (z.1, y)) z.2
  have hr := difference_quotient_bound (hm.comp (measurable_const.prodMk measurable_id))
    (fun y => hC (z.1, y)) hK (fun y u => hR (z.1, y) u) ht z.2
  exact ((abs_add_le _ _).trans (add_le_add hl hr)).trans_eq (by ring)

#print axioms pair_generator_limit
#print axioms pair_quotient_bound

end CriticalFK.F04.Semigroup
