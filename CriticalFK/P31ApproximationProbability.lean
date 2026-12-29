import CriticalFK.P31ScalingLimits
import CriticalFK.P31TailLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma uniform_probability_of_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : ℕ → Ω → ℝ≥0 → ℝ}
    {E : ℕ → Ω → ℝ} (hE : ∀ n, Measurable (E n))
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => E n ω) atTop (𝓝 0)) {T : ℝ≥0}
    (hb : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, |X n ω t| ≤ E n ω)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, u < |X n ω t|}) atTop (𝓝 0) := by
  have hi := tendstoInMeasure_of_tendsto_ae (fun n => (hE n).aestronglyMeasurable) hlim
  have h := (tendstoInMeasure_iff_norm.mp hi) u hu
  simp only [sub_zero, Real.norm_eq_abs] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  filter_upwards [hb n] with ω hω
  rintro ⟨t, ht, hu'⟩
  exact (hu'.trans_le (hω t ht)).le.trans (le_abs_self _)

theorem transported_cutoff_probability {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : Ω → Measure JumpSpace} {c δ : ℝ}
    (hc : 0 ≤ c) (hN : MoT.Lev.IsPoisson N (intensity c 1 false) P)
    (hm : Measurable N) (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1))
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (T : ℝ≥0) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun n => P {ω | ∃ t ≤ T,
      u < |compensatedSum c (r n) skew (transportAtoms (r n) skew (N ω)) δ t -
        cutoffSum (N ω) δ t|}) atTop (𝓝 0) := by
  haveI := MoT.POIA.isProbabilityMeasure hN
  let E : ℕ → Ω → ℝ := fun n ω => tailError (N ω) (r n) skew δ T +
    T * |cutoffDrift c (r n) skew δ|
  apply uniform_probability_of_bound (E := E)
    (fun n => ((measurable_tailError (r n) skew δ T).comp hm).add_const _) _ _ hu
  · filter_upwards [poisson_tail_integrable hc criticalIndex false hN (sq_pos_of_pos hδ) T,
      poisson_no_abs_level (δ := δ) hN hm] with ω hi hno
    have h1 := tailError_limit hi hno skew r hr
    have h2 := (((cutoff_drift_limit c δ hδ skew).comp hr).abs).const_mul (T : ℝ)
    simpa only [E, abs_zero, mul_zero, add_zero, Function.comp_def] using h1.add h2
  · intro n
    filter_upwards [poisson_tail_integrable hc criticalIndex false hN (sq_pos_of_pos hδ) T] with ω hi t ht
    exact transported_compensated_bound hδ hδ1 hi (r n) skew ht

lemma tendsto_zero_of_approximate_bounds {f : ℕ → ℝ≥0∞} {B : ℕ → ℕ → ℝ≥0∞}
    {b : ℕ → ℝ≥0∞} (hB : ∀ k, Tendsto (B k) atTop (𝓝 (b k)))
    (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ k n, f n ≤ B k n) :
    Tendsto f atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact False.elim ((not_lt_of_ge bot_le) ha)
  · intro a ha
    obtain ⟨k, hk⟩ := (hb.eventually (gt_mem_nhds ha)).exists
    filter_upwards [(hB k).eventually (gt_mem_nhds hk)] with n hn
    exact (hle k n).trans_lt hn

lemma maximal_bound_index_limit {c δ u : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hu : 0 < u) (T : ℝ≥0) (skew : Bool) (r : ℕ → Index)
    (hr : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => ENNReal.ofReal (2 * Real.exp
      (-u ^ 2 / (2 * (T * varianceRate c (r n) skew δ + δ * u / 3))))) atTop
      (𝓝 (ENNReal.ofReal (2 * Real.exp
        (-u ^ 2 / (2 * (T * varianceRate c 1 false δ + δ * u / 3)))))) := by
  have hv : ContinuousAt (fun a : ℝ => varianceRate c a skew δ) 1 := by
    unfold varianceRate
    apply ContinuousAt.div
    · exact (continuousAt_const.mul ((continuous_positiveWeight skew).continuousAt.const_add 1)).mul
        (continuousAt_const.rpow (continuousAt_const.sub continuousAt_id) (Or.inl hδ.ne'))
    · exact continuousAt_const.sub continuousAt_id
    · norm_num
  have he : varianceRate c 1 skew δ = varianceRate c 1 false δ := by
    simp only [varianceRate, positiveWeight_one]
  have hd : 2 * ((T : ℝ) * varianceRate c 1 false δ + δ * u / 3) ≠ 0 := by
    have hv := varianceRate_pos hc criticalIndex false hδ
    change 0 < varianceRate c 1 false δ at hv
    positivity
  have h := (tendsto_const_nhds (x := -u ^ 2)).div ((((hv.tendsto.comp hr).const_mul (T : ℝ)).add
    tendsto_const_nhds).const_mul 2) (by rw [he]; exact hd)
  change Tendsto (fun n => -u ^ 2 /
    (2 * ((T : ℝ) * varianceRate c (r n) skew δ + δ * u / 3))) atTop
    (𝓝 (-u ^ 2 / (2 * ((T : ℝ) * varianceRate c 1 skew δ + δ * u / 3)))) at h
  have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_exp.continuousAt.tendsto.comp h).const_mul 2)
  simpa only [he, Function.comp_def] using hE

end CriticalFK.P31
