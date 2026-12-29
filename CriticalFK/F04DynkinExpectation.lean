import CriticalFK.F04WeakGenerator
import CriticalFK.F04ExpectationContinuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The integrated generator identity against past-measurable weights. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Markov
open CriticalFK.F04.Semigroup

lemma right_derivative_of_nnreal_increment {F : ℝ≥0 → ℝ} {s : ℝ≥0} {d : ℝ}
    (h : Tendsto (fun t : ℝ≥0 => (F (s + t) - F s) / (t : ℝ)) (𝓝[>] 0) (𝓝 d)) :
    HasDerivWithinAt (fun r : ℝ => F r.toNNReal) d (Ioi (s : ℝ)) s := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr
  have ht : Tendsto (fun r : ℝ => (r - (s : ℝ)).toNNReal) (𝓝[>] (s : ℝ))
      (𝓝[>] (0 : ℝ≥0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hc : Continuous (fun r : ℝ => (r - (s : ℝ)).toNNReal) := by fun_prop
      simpa only [sub_self, Real.toNNReal_zero] using (hc.tendsto (s : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi (s : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact Real.toNNReal_pos.mpr (sub_pos.mpr hr)
  apply (h.comp ht).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.le
  have hs : s + (r - (s : ℝ)).toNNReal = r.toNNReal := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hr.le), Real.coe_toNNReal _ hr0]
    ring
  change (F (s + (r - (s : ℝ)).toNNReal) - F s) / ((r - (s : ℝ)).toNNReal : ℝ) = _
  rw [hs, Real.coe_toNNReal _ (sub_nonneg.mpr hr.le)]
  simp only [slope_def_field, Real.toNNReal_coe]

theorem raw_dynkin_expectation {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {s t : ℝ≥0} (hst : s ≤ t) {W : CadlagPath → ℝ} (hW : Measurable[𝓕 s] W)
    {B : ℝ} (hB : ∀ w, |W w| ≤ B) {f : (ℝ × ℝ) → ℝ} (hf : Continuous f)
    {C K : ℝ} (hC : ∀ z, |f z| ≤ C) (hK : 0 ≤ K)
    (hL : ∀ z u, |leftDifference f z u| ≤ K * u ^ 2)
    (hR : ∀ z u, |rightDifference f z u| ≤ K * u ^ 2) (z : ℝ × ℝ) :
    (∫ w, W w * f (z + w.val t) ∂P) - ∫ w, W w * f (z + w.val s) ∂P =
      ∫ r in (s : ℝ)..(t : ℝ), (∫ w, W w * pairGenerator f (z + w.val r.toNNReal) ∂P) := by
  have hmW : Measurable W := hW.mono (𝓕.le s) le_rfl
  have hg : Continuous (pairGenerator f) :=
    (continuous_leftGenerator hf hC hK hL).add (continuous_rightGenerator hf hC hK hR)
  have hgb : ∀ q, |pairGenerator f q| ≤ 2 * ∫ u, envelope C K u := fun q => by
    exact ((abs_add_le _ _).trans (add_le_add (leftGenerator_bound hf.measurable hC hK hL q)
      (rightGenerator_bound hf.measurable hC hK hR q))).trans_eq (by ring)
  let F : ℝ → ℝ := fun r => ∫ w, W w * f (z + w.val r.toNNReal) ∂P
  let G : ℝ → ℝ := fun r => ∫ w, W w * pairGenerator f (z + w.val r.toNNReal) ∂P
  have hFc : Continuous F := (continuous_raw_expectation hP hmW hB hf hC z).comp
    continuous_real_toNNReal
  have hGc : Continuous G := (continuous_raw_expectation hP hmW hB hg hgb z).comp
    continuous_real_toNNReal
  have hderiv : ∀ r ∈ Ioo (s : ℝ) (t : ℝ), HasDerivWithinAt F (G r) (Ioi r) r := by
    intro r hr
    have hr0 : 0 ≤ r := s.coe_nonneg.trans hr.1.le
    have hsr : s ≤ r.toNNReal := by
      apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ hr0]
      exact hr.1.le
    have hm : Measurable[𝓕 r.toNNReal] W := hW.mono (𝓕.mono hsr) le_rfl
    have hd := right_derivative_of_nnreal_increment
      (F := fun u => ∫ w, W w * f (z + w.val u) ∂P) (s := r.toNNReal) (d := G r)
      (raw_weighted_generator_limit hP h𝓕 r.toNNReal hm hB hf hC hK hL hR z)
    simpa only [Real.coe_toNNReal _ hr0] using hd
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
    (show (s : ℝ) ≤ t from hst) hFc.continuousOn hderiv (hGc.intervalIntegrable _ _)
  simpa only [F, G, Real.toNNReal_coe] using he.symm

#print axioms right_derivative_of_nnreal_increment
#print axioms raw_dynkin_expectation

end CriticalFK.F04.Markov
