import CriticalFK.P306Weighted

/-! P885: removing the truncation of a varying density. If the lifted laws (point, density)
converge weakly to the graph of `w`, and the density has uniformly small tails, then the
reweighted laws converge weakly to the law with density `w`, and no mass is lost. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace CriticalFK.P885

/-- The law of the point, reweighted by the second coordinate. -/
def project {E : Type*} [MeasurableSpace E] (μ : Measure (E × ℝ)) : Measure E :=
  (μ.withDensity fun z => ENNReal.ofReal z.2).map Prod.fst

variable {E : Type*} [MeasurableSpace E]

lemma weight_measurable : Measurable fun z : E × ℝ => ENNReal.ofReal z.2 :=
  measurable_snd.ennreal_ofReal

lemma project_univ (μ : Measure (E × ℝ)) :
    project μ univ = ∫⁻ z, ENNReal.ofReal z.2 ∂μ := by
  rw [project, Measure.map_apply measurable_fst .univ, preimage_univ,
    withDensity_apply _ .univ, Measure.restrict_univ]

lemma integrable_weight (μ : Measure (E × ℝ)) [IsFiniteMeasure (project μ)] :
    Integrable (fun z : E × ℝ => max 0 z.2) μ := by
  refine ⟨(measurable_const.max measurable_snd).aestronglyMeasurable, ?_⟩
  have h0 : 0 ≤ᵐ[μ] fun z : E × ℝ => max 0 z.2 := ae_of_all _ fun z => le_max_left _ _
  rw [hasFiniteIntegral_iff_ofReal h0]
  have h := measure_lt_top (project μ) univ
  rw [project_univ] at h
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max] using h

lemma project_graph (R : Measure E) (w : E → ℝ) (hw : Measurable w) :
    project (R.map fun z => (z,w z)) = R.withDensity fun z => ENNReal.ofReal (w z) := by
  have hg : Measurable fun z => (z,w z) := measurable_id.prodMk hw
  ext A hA
  rw [project, Measure.map_apply measurable_fst hA, withDensity_apply _ (measurable_fst hA),
    withDensity_apply _ hA, setLIntegral_map (measurable_fst hA) weight_measurable hg]
  rfl

variable [TopologicalSpace E] [BorelSpace E]

lemma integral_project (μ : Measure (E × ℝ)) (f : BoundedContinuousFunction E ℝ) :
    ∫ x, f x ∂project μ = ∫ z, max 0 z.2 * f z.1 ∂μ := by
  rw [project, integral_map measurable_fst.aemeasurable
    f.continuous.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul weight_measurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [ENNReal.toReal_ofReal', smul_eq_mul, max_comm]

/-- The error of the truncation is at most the tail mass. -/
lemma truncation_error (μ : Measure (E × ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure (project μ)]
    (f : BoundedContinuousFunction E ℝ) {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (h : (∫⁻ z in {z : E × ℝ | C < z.2}, ENNReal.ofReal z.2 ∂μ) ≤ ENNReal.ofReal ε) :
    |∫ x, f x ∂project μ - ∫ z, P306.weightedTest f C hC z ∂μ| ≤ ‖f‖ * ε := by
  have hi := integrable_weight μ
  have hS : MeasurableSet {z : E × ℝ | C < z.2} := measurableSet_lt measurable_const measurable_snd
  have h1 : Integrable (fun z : E × ℝ => max 0 z.2 * f z.1) μ :=
    hi.mul_bdd (c := ‖f‖) (f.continuous.measurable.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun z => f.norm_coe_le_norm _)
  have h2 : Integrable (P306.weightedTest f C hC) μ := by
    refine Integrable.mono' (hi.mul_const ‖f‖) (((measurable_const.min
      (measurable_const.max measurable_snd)).mul
        (f.continuous.measurable.comp measurable_fst)).aestronglyMeasurable) (ae_of_all _ fun z => ?_)
    change ‖min C (max 0 z.2) * f z.1‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (le_min hC (le_max_left _ _))]
    exact mul_le_mul (min_le_right _ _) (f.norm_coe_le_norm _) (norm_nonneg _) (le_max_left _ _)
  rw [integral_project, ← integral_sub h1 h2, ← Real.norm_eq_abs]
  have hb : ∀ z : E × ℝ, ‖max 0 z.2 * f z.1 - P306.weightedTest f C hC z‖ ≤
      ‖f‖ * {z : E × ℝ | C < z.2}.indicator (fun z => max 0 z.2) z := fun z => by
    change ‖max 0 z.2 * f z.1 - min C (max 0 z.2) * f z.1‖ ≤ _
    rw [← sub_mul, norm_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _) |>.trans
      (mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) ?_)
    · by_cases hz : C < z.2
      · rw [indicator_of_mem (show z ∈ {z : E × ℝ | C < z.2} from hz), Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.2 (min_le_right _ _))]
        linarith [le_min hC (le_max_left 0 z.2)]
      · rw [indicator_of_notMem (show z ∉ {z : E × ℝ | C < z.2} from hz),
          min_eq_right (max_le hC (not_lt.1 hz)), sub_self, norm_zero]
    · exact indicator_nonneg (fun _ _ => le_max_left _ _) _
  refine (norm_integral_le_of_norm_le ((hi.indicator hS).const_mul _) (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul, integral_indicator hS]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h0 : 0 ≤ᵐ[μ.restrict {z : E × ℝ | C < z.2}] fun z : E × ℝ => max 0 z.2 :=
    ae_of_all _ fun z => le_max_left _ _
  rw [integral_eq_lintegral_of_nonneg_ae h0
    (measurable_const.max measurable_snd).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal hε ?_
  simpa only [ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max] using h

/-- The whole passage to the limit: total mass and weak convergence. -/
theorem weak_of_tails {μ : ℕ → Measure (E × ℝ)} {R : Measure E} [IsFiniteMeasure R] {w : E → ℝ}
    (hw : Measurable w) (hp : ∀ᶠ j in atTop, IsProbabilityMeasure (project (μ j)))
    (hf : ∀ j, IsFiniteMeasure (project (μ j)))
    (hlim : S03.WeakLimit μ (R.map fun z => (z,w z)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      (∫⁻ z in {z : E × ℝ | C < z.2}, ENNReal.ofReal z.2 ∂μ j) ≤ ENNReal.ofReal ε) :
    IsProbabilityMeasure (R.withDensity fun z => ENNReal.ofReal (w z)) ∧
    S03.WeakLimit (fun j => project (μ j)) (R.withDensity fun z => ENNReal.ofReal (w z)) := by
  set ν : Measure (E × ℝ) := R.map fun z => (z,w z) with hν
  have := hlim.1
  have := hlim.2.1
  let one := BoundedContinuousFunction.const E (1 : ℝ)
  have h1 : ∀ (C : ℝ) (hC : 0 ≤ C) (z : E × ℝ),
      P306.weightedTest one C hC z = min C (max 0 z.2) := fun C hC z => mul_one _
  -- the truncated masses of the limit are at most one
  have hm : ∀ n : ℕ, ∫⁻ z, ENNReal.ofReal (min (n : ℝ) (max 0 z.2)) ∂ν ≤ 1 := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal
      (((P306.weightedTest one n hn).integrable ν).congr (ae_of_all _ (h1 n hn)))
      (ae_of_all _ fun z => le_min hn (le_max_left _ _)), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hlim.2.2 (P306.weightedTest one n hn)
    simp only [h1] at h
    refine le_of_tendsto h ?_
    filter_upwards [hp] with j hj
    have hi := integrable_weight (μ j)
    calc _ ≤ ∫ z, max 0 z.2 ∂μ j := integral_mono
            (((P306.weightedTest one n hn).integrable (μ j)).congr (ae_of_all _ (h1 n hn))) hi
            fun z => min_le_right _ _
      _ = ∫ x, one x ∂project (μ j) := by
            rw [integral_project]; exact integral_congr_ae (ae_of_all _ fun z => (mul_one _).symm)
      _ = 1 := by simp [one]
  have hsup : ∀ z : E × ℝ, Tendsto (fun n : ℕ => ENNReal.ofReal (min (n : ℝ) (max 0 z.2)))
      atTop (𝓝 (ENNReal.ofReal z.2)) := fun z => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 0 z.2)] with n hn
    rw [min_eq_right hn, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  have hfin : IsFiniteMeasure (project ν) := by
    refine ⟨?_⟩
    rw [project_univ]
    refine lt_of_le_of_lt (le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (fun n =>
      ((measurable_const.min (measurable_const.max measurable_snd)).ennreal_ofReal).aemeasurable)
      (ae_of_all _ fun z m n hmn => ENNReal.ofReal_le_ofReal
        (min_le_min_right _ (Nat.cast_le.2 hmn))) (ae_of_all _ hsup)) hm) ENNReal.one_lt_top
  -- the limit has small tails as well
  have htail : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, C ≤ D →
      (∫⁻ z in {z : E × ℝ | D < z.2}, ENNReal.ofReal z.2 ∂ν) ≤ ENNReal.ofReal ε := by
    intro ε hε
    have hS : ∀ n : ℕ, MeasurableSet {z : E × ℝ | (n : ℝ) < z.2} := fun n =>
      measurableSet_lt measurable_const measurable_snd
    have hd : Tendsto (fun n : ℕ => ∫⁻ z in {z : E × ℝ | (n : ℝ) < z.2}, ENNReal.ofReal z.2 ∂ν)
        atTop (𝓝 0) := by
      have h := tendsto_lintegral_of_dominated_convergence (μ := ν) (f := fun _ => 0)
        (F := fun (n : ℕ) => {z : E × ℝ | (n : ℝ) < z.2}.indicator fun z => ENNReal.ofReal z.2)
        (fun z => ENNReal.ofReal z.2) (fun n => weight_measurable.indicator (hS n))
        (fun n => ae_of_all _ fun z => indicator_le_self _ _ _)
        (by rw [← project_univ]; exact measure_ne_top _ _)
        (ae_of_all _ fun z => by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop z.2] with n hn
          exact (indicator_of_notMem (show z ∉ {z : E × ℝ | (n : ℝ) < z.2} from not_lt.2 hn) _).symm)
      simpa only [lintegral_zero, lintegral_indicator (hS _)] using h
    obtain ⟨n, hn, hn0⟩ := ((hd.eventually_le_const (ENNReal.ofReal_pos.2 hε)).and
      (eventually_gt_atTop 0)).exists
    exact ⟨n, Nat.cast_pos.2 hn0, fun D hD =>
      (lintegral_mono_set fun z hz => lt_of_le_of_lt hD hz).trans hn⟩
  have hconv : ∀ f : BoundedContinuousFunction E ℝ, Tendsto (fun j => ∫ x, f x ∂project (μ j))
      atTop (𝓝 (∫ x, f x ∂project ν)) := by
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ‖f‖ * δ ≤ ε / 4 := by
      refine ⟨ε / 4 / (‖f‖ + 1), by positivity, ?_⟩
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg f]
    obtain ⟨C, hC, h2⟩ := ht δ hδ
    obtain ⟨C', hC', h3⟩ := htail δ hδ
    have hD : 0 ≤ max C C' := hC.le.trans (le_max_left _ _)
    have h4 := truncation_error ν f hD hδ.le (h3 _ (le_max_right _ _))
    have h5 := (Metric.tendsto_nhds.1 (hlim.2.2 (P306.weightedTest f _ hD))) (ε / 4) (by positivity)
    filter_upwards [h2, h5] with j h2 h5
    have hs : {z : E × ℝ | max C C' < z.2} ⊆ {z | C < z.2} := fun z hz =>
      lt_of_le_of_lt (le_max_left C C') (show max C C' < z.2 from hz)
    have h6 := truncation_error (μ j) f hD hδ.le ((lintegral_mono_set hs).trans h2)
    rw [Real.dist_eq] at h5 ⊢
    rw [abs_le] at h4 h6
    rw [abs_lt] at h5 ⊢
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, h6.1, h6.2]
  rw [← project_graph R w hw]
  refine ⟨⟨?_⟩, hf, hfin, hconv⟩
  have h := hconv one
  have h7 : Tendsto (fun j => ∫ x, one x ∂project (μ j)) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (hp.mono fun j hj => by simp [one])
  have h8 := tendsto_nhds_unique h h7
  simp only [one, BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h8
  exact (ENNReal.toReal_eq_one_iff _).1 h8

end CriticalFK.P885
