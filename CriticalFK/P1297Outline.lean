import CriticalFK.P563Plan
import CriticalFK.P562Records
import Mathlib.MeasureTheory.Measure.Prokhorov

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

namespace CriticalFK.P1297
open I01

instance primaryNode_t2 : T2Space S12.PrimaryNode := by
  unfold I01.primaryNodeTopology
  infer_instance

instance primaryInput_t2 : T2Space S12.PrimaryInput := by
  unfold I01.primaryInputTopology
  infer_instance

instance blockPayload_t2 : T2Space BlockPayload := by
  unfold I01.blockPayloadTopology
  infer_instance

instance chartRecord_t2 (c : FiniteChartCode) : T2Space (ChartRecord c) :=
  inferInstance

/-- The fallback normalization also covers all exceptional initial scales. -/
theorem completedReference_probability (c : FiniteChartCode) (P : ℝ) :
    IsProbabilityMeasure (completedReferenceLaw c P) := by
  have : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) := fun b =>
    I01.D7_14_actual_of S13.reference_probability c b P
  have := P562.nuisanceKernel_markov c P
  change IsProbabilityMeasure (_ ⊗ₘ _)
  infer_instance

/-- No lower bound on the scale is needed for probability of the readout. -/
theorem completedRecord_probability (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) :
    IsProbabilityMeasure (completedRecordLaw c P r) := by
  have := completedReference_probability c P
  have := P562.blockSeedsLaw_probability
  exact (Measure.isProbabilityMeasure_map_iff
    (P562.recordOf_measurable hB c P r hr).aemeasurable).2 inferInstance

/-- Compactness supplies a cluster law; Cauchy test integrals identify it as
the limit of the original sequence, without taking a further size sequence. -/
theorem weakLimit_of_tight_cauchy {E : Type} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E]
    (μ : ℕ → Measure E) (hp : ∀ n, IsProbabilityMeasure (μ n))
    (ht : IsTightMeasureSet (range μ))
    (hc : ∀ f : BoundedContinuousFunction E ℝ,
      CauchySeq (fun n => ∫ x, f x ∂μ n)) :
    ∃ R : Measure E, IsProbabilityMeasure R ∧ S03.WeakLimit μ R := by
  let ν : ℕ → ProbabilityMeasure E := fun n => ⟨μ n, hp n⟩
  have hcompact : IsCompact (closure (range ν)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact mem_range_self n
  obtain ⟨R, _, hR⟩ := hcompact.exists_mapClusterPt
    (show map ν atTop ≤ 𝓟 (closure (range ν)) by
      rw [Filter.le_principal_iff, Filter.mem_map]
      exact Filter.Eventually.of_forall (fun n => subset_closure (mem_range_self n)))
  obtain ⟨U, hU, hlim⟩ := mapClusterPt_iff_ultrafilter.1 hR
  have : ∀ n, IsProbabilityMeasure (μ n) := hp
  refine ⟨R, inferInstance, (fun n => inferInstance), inferInstance, ?_⟩
  intro f
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc f)
  have hb := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hlim) f
  have hab : a = ∫ x, f x ∂(R : Measure E) :=
    tendsto_nhds_unique (ha.mono_left hU) hb
  exact hab ▸ ha

/-- Initial compiled outline: the two analytic obligations are tightness
and Cauchy test integrals. The public theorem will require neither premise. -/
theorem Gap1_outline (hB : I01.BlockReadoutBorel)
    (ht : OnBlockCharts fun p F _ c => IsTightMeasureSet
      (range (fun j => completedRecordLaw c (p.scale j) (F j c))))
    (hc : OnBlockCharts fun p F _ c =>
      ∀ f : BoundedContinuousFunction (ChartRecord c) ℝ,
        CauchySeq (fun j => ∫ e, f e ∂completedRecordLaw c (p.scale j) (F j c))) :
    P563.Gap1 := by
  intro Ω _ p F L hex c hsep
  exact weakLimit_of_tight_cauchy _
    (fun j => completedRecord_probability hB c _ _ (hex.2.1.1 j c))
    (ht Ω p F L hex c hsep) (hc Ω p F L hex c hsep)

end CriticalFK.P1297
