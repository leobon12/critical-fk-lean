import CriticalFK.P574Topology
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P580: a set of limit readings near which all late samples lie in events of vanishing
probability is null (portmanteau for open sets, p. 196). -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P580

theorem open_null {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n)) (hν : IsProbabilityMeasure ν)
    {U : Set X} (hU : IsOpen U) (h0 : Tendsto (fun n => μ n U) atTop (𝓝 0)) : ν U = 0 := by
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 hμ
  let G : ℕ → ProbabilityMeasure X := fun n => ⟨μ (n+n₀), hn _ (Nat.le_add_left _ _)⟩
  let ν' : ProbabilityMeasure X := ⟨ν,hν⟩
  have ht : Tendsto G atTop (𝓝 ν') := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact fun f => (h.2.2 f).comp (tendsto_add_atTop_nat n₀)
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hU
  have h2 : Tendsto (fun n => (G n : Measure X) U) atTop (𝓝 0) :=
    h0.comp (tendsto_add_atTop_nat n₀)
  rw [h2.liminf_eq] at h1
  exact le_antisymm h1 zero_le

/-- `G n e` are events of vanishing probability, for countably many types `e`. -/
theorem null_of_local {X Ω I : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] [SecondCountableTopology X] [MeasurableSpace Ω] [Countable I]
    {μ : ℕ → Measure Ω} (hμ : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    {f : ℕ → Ω → X} (hf : ∀ n, Measurable (f n)) {ν : Measure X}
    (hν : IsProbabilityMeasure ν) (h : S03.WeakLimit (fun n => (μ n).map (f n)) ν)
    (G : I → ℕ → Set Ω) (hG : ∀ e, Tendsto (fun n => μ n (G e n)) atTop (𝓝 0))
    (E : Set X) (hE : ∀ x ∈ E, ∃ e, ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ z, f n z ∈ U → z ∈ G e n) :
    ν E = 0 := by
  refine measure_null_of_locally_null E fun x hx => ?_
  obtain ⟨e,U,hU,hn⟩ := hE x hx
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.1 hU
  refine ⟨V, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV), open_null h ?_ hν hV ?_⟩
  · filter_upwards [hμ] with n hn
    exact (Measure.isProbabilityMeasure_map_iff (hf n).aemeasurable).2 hn
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hG e)
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hn] with n hn
    rw [Measure.map_apply (hf n) hV.measurableSet]
    exact measure_mono fun z hz => hn z (hVU hz)

end CriticalFK.P580
