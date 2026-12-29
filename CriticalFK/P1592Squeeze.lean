import CriticalFK.P1592Area

/-! P1592: a coordinate which is bounded below by good approximations, and whose own law converges to the right limit, converges
jointly with everything else. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P1592
open P564 P1193

/-- A bounded coordinate on `[0, ∞]`. -/
def bd (a : ℝ≥0∞) : ℝ := (ENNReal.orderIsoUnitIntervalBirational a : ℝ)

theorem bd_continuous : Continuous bd :=
  continuous_subtype_val.comp ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.continuous

theorem bd_mono : Monotone bd := fun _ _ h => ENNReal.orderIsoUnitIntervalBirational.monotone h

theorem bd_mem (a : ℝ≥0∞) : bd a ∈ Icc (0 : ℝ) 1 := (ENNReal.orderIsoUnitIntervalBirational a).2

def bdF : ℝ≥0∞ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup bd bd_continuous 1 fun a => by
  rw [Real.norm_of_nonneg (bd_mem a).1]; exact (bd_mem a).2

theorem lip_tests {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (hX : Good X) {μ : ℕ → Measure (ℝ≥0∞ × X)}
    {ν : Measure (ℝ≥0∞ × X)} (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : ∀ f : (ℝ≥0∞ × X) →ᵇ ℝ, (∃ L : ℝ, 0 ≤ L ∧ ∀ a b x, |f (a, x) - f (b, x)| ≤ L * |bd a - bd b|) →
      Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂ν))) (f : (ℝ≥0∞ × X) →ᵇ ℝ) :
    Tendsto (fun j => ∫ z, f z ∂μ j) atTop (𝓝 (∫ z, f z ∂ν)) := by
  obtain ⟨_, _, _⟩ := hX
  let _ := pseudoMetrizableSpacePseudoMetric X
  let φ : ℝ≥0∞ × X ≃ₜ Icc (0 : ℝ) 1 × X := ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.prodCongr (Homeomorph.refl X)
  have mφ : Measurable φ := φ.continuous.measurable
  have tr : ∀ (m : Measure (ℝ≥0∞ × X)) (g : Icc (0 : ℝ) 1 × X → ℝ), Continuous g → ∫ z, g z ∂m.map φ = ∫ z, g (φ z) ∂m :=
    fun m g hg => im mφ hg.measurable
  let M : ℕ → ProbabilityMeasure (Icc (0 : ℝ) 1 × X) := fun j => ⟨(μ j).map φ, prob_map (hμ j) mφ⟩
  let N : ProbabilityMeasure (Icc (0 : ℝ) 1 × X) := ⟨ν.map φ, prob_map hν mφ⟩
  have h1 : Tendsto M atTop (𝓝 N) := by
    refine tendsto_iff_forall_lipschitz_integral_tendsto.2 fun g hb ⟨L, hL⟩ => ?_
    change Tendsto (fun j => ∫ z, g z ∂(μ j).map φ) atTop (𝓝 (∫ z, g z ∂ν.map φ))
    simp only [tr _ _ hL.continuous]
    refine h ⟨⟨fun z => g (φ z), hL.continuous.comp φ.continuous⟩, ?_⟩ ⟨L, L.2, fun a b x => ?_⟩
    · obtain ⟨C, hC⟩ := hb
      exact ⟨C, fun x y => hC _ _⟩
    · have h2 := hL.dist_le_mul (φ (a, x)) (φ (b, x))
      refine h2.trans (le_of_eq ?_)
      congr 1
      change dist (ENNReal.orderIsoUnitIntervalBirational a, x) (ENNReal.orderIsoUnitIntervalBirational b, x) = _
      rw [Prod.dist_eq]
      simp only [dist_self]
      rw [max_eq_left dist_nonneg]
      rfl
  have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 (f.compContinuous ⟨φ.symm, φ.symm.continuous⟩)
  change Tendsto (fun j => ∫ z, f (φ.symm z) ∂(μ j).map φ) atTop (𝓝 (∫ z, f (φ.symm z) ∂ν.map φ)) at h2
  have h3 : ∀ m : Measure (ℝ≥0∞ × X), ∫ z, f (φ.symm z) ∂m.map φ = ∫ z, f z ∂m := fun m => by
    refine (tr m (fun z => f (φ.symm z)) (f.continuous.comp φ.symm.continuous)).trans ?_
    simp only [φ.symm_apply_apply]
  simpa only [h3] using h2

theorem squeeze_law {X Ω Ω' : Type*} [TopologicalSpace X] [MeasurableSpace X] (hX : Good X) [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : ℕ → Measure Ω} {ν : Measure Ω'} (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    {A : ℕ → Ω → ℝ≥0∞} {S : ℕ → ℕ → Ω → ℝ≥0∞} {W : ℕ → Ω → X} (mA : ∀ j, Measurable (A j)) (mS : ∀ k j, Measurable (S k j))
    (mW : ∀ j, Measurable (W j)) {A' : Ω' → ℝ≥0∞} {S' : ℕ → Ω' → ℝ≥0∞} {W' : Ω' → X} (mA' : AEMeasurable A' ν)
    (mS' : ∀ k, AEMeasurable (S' k) ν) (mW' : AEMeasurable W' ν)
    (h1 : ∀ k, ∀ᶠ j in atTop, ∀ᵐ ω ∂μ j, S k j ω ≤ A j ω)
    (h2 : ∀ᶠ k in atTop, ∀ g : (ℝ≥0∞ × X) →ᵇ ℝ, Tendsto (fun j => ∫ ω, g (S k j ω, W j ω) ∂μ j) atTop (𝓝 (∫ ω, g (S' k ω, W' ω) ∂ν)))
    (h3 : ∀ g : ℝ≥0∞ →ᵇ ℝ, Tendsto (fun j => ∫ ω, g (A j ω) ∂μ j) atTop (𝓝 (∫ ω, g (A' ω) ∂ν)))
    (h4 : ∀ᵐ ω ∂ν, Tendsto (fun k => S' k ω) atTop (𝓝 (A' ω)))
    (g : (ℝ≥0∞ × X) →ᵇ ℝ) : Tendsto (fun j => ∫ ω, g (A j ω, W j ω) ∂μ j) atTop (𝓝 (∫ ω, g (A' ω, W' ω) ∂ν)) := by
  have hX' := hX
  obtain ⟨_, _, _⟩ := hX'
  have e1 : ∀ j (f : (ℝ≥0∞ × X) →ᵇ ℝ), ∫ z, f z ∂(μ j).map (fun ω => (A j ω, W j ω)) = ∫ ω, f (A j ω, W j ω) ∂μ j := fun j f =>
    im ((mA j).prodMk (mW j)) f.continuous.measurable
  have e2 : ∀ (f : (ℝ≥0∞ × X) →ᵇ ℝ), ∫ z, f z ∂ν.map (fun ω => (A' ω, W' ω)) = ∫ ω, f (A' ω, W' ω) ∂ν := fun f =>
    integral_map (mA'.prodMk mW') f.continuous.measurable.aestronglyMeasurable
  have main := lip_tests hX (μ := fun j => (μ j).map fun ω => (A j ω, W j ω)) (ν := ν.map fun ω => (A' ω, W' ω))
    (fun j => prob_map (hμ j) ((mA j).prodMk (mW j))) ((Measure.isProbabilityMeasure_map_iff (mA'.prodMk mW')).2 hν)
    (fun f ⟨L, hL0, hL⟩ => ?_) g
  · simpa only [e1, e2] using main
  simp only [e1, e2]
  -- the limit of the approximations
  have l1 : Tendsto (fun k => ∫ ω, f (S' k ω, W' ω) ∂ν) atTop (𝓝 (∫ ω, f (A' ω, W' ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
      (fun k => (f.continuous.measurable.comp_aemeasurable ((mS' k).prodMk mW')).aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun ω => f.norm_coe_le_norm _) ?_
    filter_upwards [h4] with ω hω
    exact (f.continuous.tendsto _).comp (hω.prodMk_nhds tendsto_const_nhds)
  have l2 : Tendsto (fun k => ∫ ω, bd (S' k ω) ∂ν) atTop (𝓝 (∫ ω, bd (A' ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (bd_continuous.measurable.comp_aemeasurable (mS' k)).aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun ω => by rw [Real.norm_of_nonneg (bd_mem _).1]; exact (bd_mem _).2) ?_
    filter_upwards [h4] with ω hω
    exact (bd_continuous.tendsto _).comp hω
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε' : 0 < ε / (8 * (L + 1)) := by positivity
  obtain ⟨k, a1, a2, a3⟩ := ((Metric.tendsto_nhds.1 l1 (ε / 4) (by positivity)).and
    ((Metric.tendsto_nhds.1 l2 _ hε').and h2)).exists
  have b1 := Metric.tendsto_nhds.1 (a3 f) (ε / 4) (by positivity)
  have b2 := Metric.tendsto_nhds.1 (a3 (bdF.compContinuous ⟨Prod.fst, continuous_fst⟩)) _ hε'
  have b3 := Metric.tendsto_nhds.1 (h3 bdF) _ hε'
  filter_upwards [b1, b2, b3, h1 k] with j c1 c2 c3 c4
  have := hμ j
  have ib : ∀ {B : Ω → ℝ≥0∞}, Measurable B → Integrable (fun ω => bd (B ω)) (μ j) := fun hB =>
    Integrable.of_bound (bd_continuous.measurable.comp hB).aestronglyMeasurable 1
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (bd_mem _).1]; exact (bd_mem _).2)
  have ig : ∀ {B : Ω → ℝ≥0∞}, Measurable B → Integrable (fun ω => f (B ω, W j ω)) (μ j) := fun hB =>
    Integrable.of_bound (f.continuous.measurable.comp (hB.prodMk (mW j))).aestronglyMeasurable ‖f‖
      (.of_forall fun ω => f.norm_coe_le_norm _)
  have d1 : |∫ ω, f (A j ω, W j ω) ∂μ j - ∫ ω, f (S k j ω, W j ω) ∂μ j| ≤
      L * (∫ ω, bd (A j ω) ∂μ j - ∫ ω, bd (S k j ω) ∂μ j) := by
    rw [← integral_sub (ig (mA j)) (ig (mS k j)), ← integral_sub (ib (mA j)) (ib (mS k j)), ← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun ω => f (A j ω, W j ω) - f (S k j ω, W j ω)) (((ib (mA j)).sub (ib (mS k j))).const_mul L) ?_
    filter_upwards [c4] with ω hω
    refine (hL _ _ _).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.2 (bd_mono hω))]
  change dist (∫ ω, bd (S k j ω) ∂μ j) (∫ ω, bd (S' k ω) ∂ν) < _ at c2
  change dist (∫ ω, bd (A j ω) ∂μ j) (∫ ω, bd (A' ω) ∂ν) < _ at c3
  rw [Real.dist_eq] at *
  have d2 : ∫ ω, bd (A j ω) ∂μ j - ∫ ω, bd (S k j ω) ∂μ j ≤ 3 * (ε / (8 * (L + 1))) := by
    linarith [(abs_lt.1 c2).1, (abs_lt.1 c3).2, (abs_lt.1 a2).1]
  have d3 : L * (3 * (ε / (8 * (L + 1)))) ≤ 3 * ε / 8 := by
    rw [show L * (3 * (ε / (8 * (L + 1)))) = 3 * ε / 8 * (L / (L + 1)) by field_simp]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have d4 := d1.trans ((mul_le_mul_of_nonneg_left d2 hL0).trans d3)
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.1 c1).1, (abs_lt.1 c1).2, (abs_lt.1 a1).1, (abs_lt.1 a1).2, (abs_le.1 d4).1, (abs_le.1 d4).2]

end CriticalFK.P1592
