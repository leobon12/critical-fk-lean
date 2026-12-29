import CriticalFK.P1295Defs

/-! P1295: passage to the weak limit of the joint records, and from the mark bounds to a
probability which has only their common null sets, and to its self-joinings. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P1295
open I01 P559

section General
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace.PseudoMetrizableSpace X] [BorelSpace X]

/-- Open sets do not gain mass in a weak limit of finite measures. -/
theorem open_le {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν) {U : Set X}
    (hU : IsOpen U) {ε : ℝ≥0∞} (hε : ε ≠ ⊤) (hj : ∀ᶠ j in atTop, μ j U ≤ ε) : ν U ≤ ε := by
  obtain ⟨h1, h2, h3⟩ := h
  let : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  by_cases hne : (Uᶜ).Nonempty
  swap
  · have hu : U = univ := by simpa [not_nonempty_iff_eq_empty] using hne
    rw [hu] at hj ⊢
    exact le_of_tendsto (P1290.mass_tendsto ⟨h1, h2, h3⟩) hj
  let f : ℕ → BoundedContinuousFunction X ℝ := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => min 1 ((n : ℝ) * Metric.infDist x Uᶜ))
      (continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt _))) 1
      (fun x => by
        have : 0 ≤ (n : ℝ) * Metric.infDist x Uᶜ := by positivity [Metric.infDist_nonneg (x := x) (s := Uᶜ)]
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one this)]
        exact min_le_left _ _)
  have hf0 : ∀ n x, 0 ≤ f n x := fun n x =>
    le_min zero_le_one (mul_nonneg n.cast_nonneg Metric.infDist_nonneg)
  have hfU : ∀ n x, f n x ≤ U.indicator (fun _ => (1:ℝ)) x := by
    intro n x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx]; exact min_le_left _ _
    · rw [indicator_of_notMem hx]
      have : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hx
      change min 1 ((n : ℝ) * Metric.infDist x Uᶜ) ≤ 0
      rw [this, mul_zero]; exact min_le_right _ _
  have hint : ∀ n, ∫ x, f n x ∂ν ≤ ε.toReal := by
    intro n
    refine le_of_tendsto (h3 (f n)) ?_
    filter_upwards [hj] with j hj
    calc ∫ x, f n x ∂μ j ≤ ∫ x, U.indicator (fun _ => (1:ℝ)) x ∂μ j :=
          integral_mono ((f n).integrable _)
            ((integrable_const 1).indicator hU.measurableSet) (hfU n)
      _ = (μ j U).toReal := by
          rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one]; rfl
      _ ≤ ε.toReal := ENNReal.toReal_mono hε hj
  have hlim : Tendsto (fun n => ∫ x, f n x ∂ν) atTop
      (𝓝 (∫ x, U.indicator (fun _ => (1:ℝ)) x ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const 1) ?_ ?_
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 n x)]; exact min_le_left _ _
    · refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx]
        have hd : 0 < Metric.infDist x Uᶜ :=
          (hU.isClosed_compl.notMem_iff_infDist_pos hne).1 (by simpa using hx)
        obtain ⟨N, hN⟩ := exists_nat_ge (1 / Metric.infDist x Uᶜ)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N] with n hn
        symm
        apply min_eq_left
        have : 1 / Metric.infDist x Uᶜ ≤ n := hN.trans (by exact_mod_cast hn)
        rwa [div_le_iff₀ hd] at this
      · refine tendsto_const_nhds.congr fun n => ?_
        exact le_antisymm (by rw [indicator_of_notMem hx]; exact hf0 n x) (hfU n x)
  have hfin := le_of_tendsto' hlim hint
  rw [integral_indicator hU.measurableSet, setIntegral_const, smul_eq_mul, mul_one] at hfin
  exact (ENNReal.toReal_le_toReal (measure_ne_top ν U) hε).1 hfin
end General

section Joint
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode}

theorem joint_open_le (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j))
    (bound : ℕ) {U : Set (BlockJoint c)} (hU : IsOpen U) {ε : ℝ≥0∞} (hε : ε ≠ ⊤)
    (h : ∀ᶠ j in atTop, finiteChartMeasure p c bound j (finiteJointAt p F c j ⁻¹' U) ≤ ε) :
    limitChartJoint p L c bound U ≤ ε := by
  have := (P1290.nice_joint c).pm
  have := (P1290.nice_joint c).bo
  refine open_le (hp.2.2.2.2.2 c bound).2.2.2.1 hU hε (h.mono fun j hj => ?_)
  change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) U ≤ ε
  rwa [Measure.map_apply (hm j) hU.measurableSet]

/-- A closed relation of finite records on the chart events holds for the limit records. -/
theorem joint_closed (hp : IsBlockExtraction p F L) (hm : ∀ j, Measurable (finiteJointAt p F c j))
    {C : Set (BlockJoint c)} (hC : IsClosed C)
    (h : ∀ bound j, ∀ z ∈ finiteChartEvent p c bound j, finiteJointAt p F c j z ∈ C) :
    ∀ᵐ x ∂jointEnvelope p L c, x ∈ C := by
  have := (P1290.nice_joint c).pm
  have := (P1290.nice_joint c).bo
  refine Measure.ae_sum_iff.2 fun bound => ?_
  have h0 := joint_open_le hp hm bound hC.isOpen_compl ENNReal.zero_ne_top
    (Eventually.of_forall fun j => le_of_eq (by
      have hms := (hm j) hC.isOpen_compl.measurableSet
      unfold finiteChartMeasure
      rw [Measure.restrict_apply hms]
      convert measure_empty (μ := p.law.prod mosaicMarkLaw)
      ext z
      simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
      exact fun h1 h2 => h1 (h bound j z h2)))
  exact measure_mono_null (fun x hx => hx) (le_antisymm h0 zero_le)
end Joint

/-- Null events of the first and of the second copy. -/
theorem joining_both {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ ν : Measure X}
    {obs : X → Y} {ρ : Measure (X × X)} (hac : μ ≪ ν) (h : LocalJoining μ obs ρ)
    {q : X → Prop} (hq : ∀ᵐ x ∂ν, q x) : ∀ᵐ v ∂ρ, q v.1 ∧ q v.2 := by
  have hμ := hac.ae_le hq
  have h1 : ∀ᵐ v ∂ρ, q v.1 := ae_of_ae_map measurable_fst.aemeasurable
    (by have := hμ; rw [← h.2.1] at this; exact this)
  have h2 : ∀ᵐ v ∂ρ, q v.2 := ae_of_ae_map measurable_snd.aemeasurable
    (by have := hμ; rw [← h.2.2.1] at this; exact this)
  exact h1.and h2

end CriticalFK.P1295
