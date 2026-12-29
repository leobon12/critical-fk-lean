import CriticalFK.P35Class

/-! P355: a map which keeps the null sets of all slab laws of one slab keeps the null sets of the maximum sampler. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355
open CriticalFK.P35

/-- One slab is enough: only the barriers have to go to infinity. -/
theorem max_null_of_slabs {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume) {m : ℝ} (hm : 0 < m)
    {N : Set S01.CylinderField} (hN : MeasurableSet N)
    (h : ∀ n : ℕ, S16.slabSampler m ((n : ℝ) + 1) (S16.endpointSampler ((n : ℝ) + 1)) N = 0) :
    S16.maximumSampler height position N = 0 := by
  lift m to ℝ≥0 using hm.le
  have hT : 0 < m := by exact_mod_cast hm
  refine (maximum_null hh hp hN).2 ((nullAll_iff _).2 fun n => ?_)
  obtain ⟨p1, c1⟩ := endpoint_class ((n : ℝ) + 1)
  exact nullB_of_slab (measurableSet_pathNull hN) ((slab_null_motion hT c1 hN).1 (h n))

theorem max_ac {height position : Measure ℝ} [IsProbabilityMeasure height] [IsProbabilityMeasure position]
    (hh : S14.SameFieldClass height volume) (hp : S14.SameFieldClass position volume) {m : ℝ} (hm : 0 < m)
    {S : S01.CylinderField → S01.CylinderField} (hS : Measurable S)
    (h : ∀ (K : ℝ), (S16.slabSampler m K (S16.endpointSampler K)).map S ≪ S16.slabSampler m K (S16.endpointSampler K)) :
    (S16.maximumSampler height position).map S ≪ S16.maximumSampler height position := by
  refine Measure.AbsolutelyContinuous.mk fun N hN h0 => ?_
  rw [Measure.map_apply hS hN]
  refine max_null_of_slabs hh hp hm (hS hN) fun n => ?_
  obtain ⟨p1, c1⟩ := endpoint_class ((n : ℝ) + 1)
  rw [← Measure.map_apply hS hN]
  exact h _ (((bridge_and_tail_class height position hh hp).2.1 m _ _ hm c1).2 h0)

theorem prob_max (height position : Measure ℝ) [IsProbabilityMeasure height] [IsProbabilityMeasure position] :
    IsProbabilityMeasure (S16.maximumSampler height position) :=
  (Measure.isProbabilityMeasure_map_iff measurable_sampler.aemeasurable).2 inferInstance

theorem ends_below (K : ℝ) : ∀ᵐ xy ∂S16.endpointSampler K, xy.1 < K ∧ xy.2 < K := by
  obtain ⟨-, c1⟩ := endpoint_class K
  exact (ae_congr_class c1).2 (ae_restrict_mem (measurableSet_Iio.prod measurableSet_Iio))

/-- A compact patch of the cylinder lies in a slab. -/
theorem exists_slab {U : Window} (h1 : IsCompact (closure (points U))) (h2 : closure (points U) ⊆ points deletedPlane) :
    ∃ m : ℝ, 0 < m ∧ points U ⊆ {z : ℂ | z ≠ 0 ∧ Real.log ‖z‖ ∈ Ioo (-m) m} := by
  have hc : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (closure (points U)) :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 ((P50.mem_deleted z).1 (h2 hz))
  obtain ⟨C, hC⟩ := h1.exists_bound_of_continuousOn hc
  refine ⟨|C| + 1, by positivity, fun z hz => ⟨(P50.mem_deleted z).1 (h2 (subset_closure hz)), abs_lt.1 ?_⟩⟩
  have := hC z (subset_closure hz)
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self C]

end CriticalFK.P355
