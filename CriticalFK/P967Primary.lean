import CriticalFK.P967Joint
import CriticalFK.P505
import CriticalFK.P574Tight
import CriticalFK.P594Topology

/-! P967: the paths of `finitePrimary` on the chart measures. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P967
open I01

/-- Random elements which converge almost surely lie in one compact set. -/
theorem held_of_ae {X E : Type} [MeasurableSpace X] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [T3Space E] [SecondCountableTopology E] [StandardBorelSpace E]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : ℕ → X → E) (hf : ∀ j, Measurable (f j))
    (g : X → E) (h : ∀ᵐ x ∂μ, Tendsto (fun j => f j x) atTop (𝓝 (g x))) :
    Held (fun _ => μ) f := by
  let _ : TopologicalSpace.MetrizableSpace E :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hg : AEMeasurable g μ := aemeasurable_of_tendsto_metrizable_ae atTop
    (fun j => (hf j).aemeasurable) h
  let L : ℕ → ProbabilityMeasure E := fun j =>
    ⟨μ.map (f j), (Measure.isProbabilityMeasure_map_iff (hf j).aemeasurable).2 inferInstance⟩
  let l : ProbabilityMeasure E :=
    ⟨μ.map g, (Measure.isProbabilityMeasure_map_iff hg).2 inferInstance⟩
  have hl : Tendsto L cofinite (𝓝 l) := by
    rw [Nat.cofinite_eq_atTop, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    have e1 : ∀ j, ∫ y, φ y ∂(L j : Measure E) = ∫ x, φ (f j x) ∂μ := fun j =>
      integral_map (hf j).aemeasurable φ.continuous.measurable.aestronglyMeasurable
    have e2 : ∫ y, φ y ∂(l : Measure E) = ∫ x, φ (g x) ∂μ :=
      integral_map hg φ.continuous.measurable.aestronglyMeasurable
    simp only [e1, e2]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖φ‖)
      (fun j => (φ.continuous.measurable.comp (hf j)).aestronglyMeasurable)
      (integrable_const _) (fun j => .of_forall fun x => φ.norm_coe_le_norm _) ?_
    filter_upwards [h] with x hx using (φ.continuous.tendsto _).comp hx
  have ht := P574.tight_of_tendsto L l hl (fun j => P574.tight_singleton _)
    (P574.tight_singleton _)
  intro η hη
  obtain ⟨K, hK, hKm⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 ht η hη
  refine ⟨K, hK, .of_forall fun j => ?_⟩
  exact (Measure.le_map_apply (hf j).aemeasurable Kᶜ).trans (hKm _ ⟨j, rfl⟩)

/-- Events of the sample: the chart measure is at most a constant times the law. -/
theorem chart_le {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ ∀ j (A : Set Ω),
      finiteChartMeasure p c bound j {z | z.1 ∈ A} ≤ C * p.law A := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  let R : Set MosaicMarks :=
    Set.univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound
  have hR : mosaicMarkLaw R < ∞ := by
    have hbox := Measure.count_apply_lt_top.mpr
      (P551.rankBox_finite (mosaicRequests c.key.requests).length bound)
    simpa [R, mosaicMarkLaw, Measure.prod_prod] using hbox
  refine ⟨mosaicMarkLaw R + 1, by simp, by simp [hR.ne], fun j A => ?_⟩
  have h1 : finiteChartMeasure p c bound j ≤ (p.law.prod mosaicMarkLaw).restrict (univ ×ˢ R) := by
    refine Measure.restrict_mono (fun z hz => ?_) le_rfl
    exact ⟨mem_univ _, mem_univ _, hz.1.1.1, hz.1.2⟩
  have hRm : MeasurableSet R := MeasurableSet.univ.prod (Set.to_countable _).measurableSet
  refine (h1 _).trans ?_
  rw [Measure.restrict_apply' (MeasurableSet.univ.prod hRm)]
  have h2 : {z : Ω × MosaicMarks | z.1 ∈ A} ∩ univ ×ˢ R ⊆ A ×ˢ R := fun z hz => ⟨hz.1, hz.2.2⟩
  refine (measure_mono h2).trans ?_
  rw [Measure.prod_prod, mul_comm]
  gcongr
  exact le_self_add

theorem held_chart {Ω E : Type} [MeasurableSpace Ω] [TopologicalSpace E] (p : PrimaryData Ω)
    [IsProbabilityMeasure p.law] (c : FiniteChartCode) (bound : ℕ) (f : ℕ → Ω → E)
    (h : Held (fun _ => p.law) f) : Held (finiteChartMeasure p c bound) fun j z => f j z.1 := by
  obtain ⟨C, hC0, hC, hle⟩ := chart_le p c bound
  intro η hη
  obtain ⟨S, hS, he⟩ := h (η / C) (ENNReal.div_pos hη.ne' hC)
  refine ⟨S, hS, he.mono fun j hj => (hle j {ω | f j ω ∉ S}).trans ?_⟩
  exact (mul_le_mul_right hj C).trans (ENNReal.mul_div_cancel hC0 hC).le

theorem PrimaryPaths_of : PrimaryPaths := by
  intro Ω _ p hp c bound a
  have : IsProbabilityMeasure p.law := hp.1.2.2.1.1
  refine held_chart p c bound (fun j ω => nodePath
    (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)) ?_
  have hlab : PrimaryLabels p := hp.1.2.2.2.2.2.2.2.1
  refine held_of_ae p.law _ (fun j => ?_) (fun ω => nodePath ((p.limit ω).tree a)) ?_
  · obtain ⟨hs, hm, hl⟩ := hp.1.2.1 j
    have hF := P505.FiniteFanRealization_of (p.scale j) hs
    have := hF.2.1
    obtain ⟨z, hz⟩ := hF.2.2.exists
    exact nodePath_continuous.measurable.comp ((hz.2.1 a).comp hm)
  · filter_upwards [hlab] with ω hω
    exact (nodePath_continuous.tendsto _).comp (hω a).2.2.2

end CriticalFK.P967
