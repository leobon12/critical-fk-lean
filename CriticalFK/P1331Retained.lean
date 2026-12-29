import CriticalFK.P1331Outline
import CriticalFK.P1298Words

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal

namespace CriticalFK.P1331
open I01

theorem coordinateLaw_eq_raw (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b)) (i : ℕ) :
    coordinateLaw c P r i =
      (completedReferenceLaw c P).map (fun k => stepWordPath P (keyWord c k i)) := by
  have := P1297.completedReference_probability c P
  have := P562.blockSeedsLaw_probability
  have hm : Measurable (fun k : RawChartKey c => stepWordPath P (keyWord c k i)) :=
    measurable_of_countable _
  rw [coordinateLaw, P1297.pathRecordLaw,
    Measure.map_map (measurable_pi_apply i) (P1297.pathRecord_continuous c).measurable,
    completedRecordLaw,
    Measure.map_map ((measurable_pi_apply i).comp (P1297.pathRecord_continuous c).measurable)
      (P562.recordOf_measurable hB c P r hr)]
  change ((completedReferenceLaw c P).prod (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)).map
    ((fun k => stepWordPath P (keyWord c k i)) ∘ Prod.fst) = _
  rw [← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem raw_block_marginal (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) :
    (completedReferenceLaw c P).map (fun k => k.1 b) = referenceBlockLaw c b P := by
  have : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) :=
    fun b => I01.D7_14_actual_of S13.reference_probability c b P
  have := P562.nuisanceKernel_markov c P
  change ((Measure.pi fun b => referenceBlockLaw c b P) ⊗ₘ _).map
    ((fun a => a b) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_pi_apply b) measurable_fst,
    ← Measure.fst, Measure.fst_compProd]
  exact (measurePreserving_eval (fun b => referenceBlockLaw c b P) b).map_eq

theorem referencePair_path (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) (r : LocalReading c b)
    (hr : Measurable r) (s : ℕ) :
    (referencePairLaw c b P r).map (fun e => e.1.2 s) =
      (referenceBlockLaw c b P).map (fun a => blockSweepPath a P s) := by
  have := I01.D7_14_actual_of S13.reference_probability c b P
  have := P562.blockSeedsLaw_probability
  have hm : Measurable (fun e : BlockParameter × BlockPayload => e.1.2 s) := by fun_prop
  rw [referencePairLaw, Measure.map_map hm (hB.1 c b P r hr)]
  change ((referenceBlockLaw c b P).prod blockSeedsLaw).map
    ((fun a => blockSweepPath a P s) ∘ Prod.fst) = _
  rw [← Measure.map_map (measurable_of_countable _) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul]

theorem coordinateLaw_retained (hB : I01.BlockReadoutBorel)
    (c : FiniteChartCode) (hc : c.Separable) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (b : Fin c.blocks) (s : ℕ) (hs : s < (compiledLayout c b).sweeps.length) :
    coordinateLaw c P r (compiledLayout c b).sweeps[s] =
      (referencePairLaw c b P (r b)).map (fun e => e.1.2 s) := by
  rw [coordinateLaw_eq_raw hB c P r hr, referencePair_path hB c P b (r b) (hr b)]
  have he : (fun k : RawChartKey c =>
      stepWordPath P (keyWord c k (compiledLayout c b).sweeps[s])) =
      (fun a => blockSweepPath a P s) ∘ (fun k : RawChartKey c => k.1 b) := by
    funext k
    rw [P1298.keyWord_retained c hc k b s hs]
    simp only [Function.comp_def, stepWordPath, blockSweepPath, hs, dite_true]
  rw [he, ← Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    raw_block_marginal]

theorem blockPair_tight (hB : I01.BlockReadoutBorel)
    {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (c : FiniteChartCode) (b : Fin c.blocks) :
    IsTightMeasureSet (range fun j => referencePairLaw c b (p.scale j) (F j c b)) := by
  let E := BlockParameter × BlockPayload
  have hm : TopologicalSpace.MetrizableSpace E :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have hp (j : ℕ) : IsProbabilityMeasure (referencePairLaw c b (p.scale j) (F j c b)) := by
    have : IsProbabilityMeasure (referenceBlockLaw c b (p.scale j)) :=
      I01.D7_14_actual_of S13.reference_probability c b (p.scale j)
    have := P562.blockSeedsLaw_probability
    exact (Measure.isProbabilityMeasure_map_iff
      (hB.1 c b _ _ (hex.2.1.1 j c b)).aemeasurable).2
        (show IsProbabilityMeasure (augmentedReferenceLaw c b (p.scale j)) by
          unfold augmentedReferenceLaw
          infer_instance)
  let μ : ℕ → ProbabilityMeasure E := fun j =>
    ⟨referencePairLaw c b (p.scale j) (F j c b), hp j⟩
  let ν : ProbabilityMeasure E := ⟨L.reference c b, (hex.2.2.1 c b).1⟩
  have hlim : Tendsto μ cofinite (𝓝 ν) := by
    rw [Nat.cofinite_eq_atTop, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact (hex.2.2.1 c b).2.2.2
  exact P574.tight_of_tendsto μ ν hlim (fun j => P574.tight_singleton _)
    (P574.tight_singleton _)

/-- All retained coordinates have compact containment on the original extraction. -/
theorem retained_tight (hB : I01.BlockReadoutBorel) :
    OnBlockCharts fun p F _ c => ∀ i, c.sweepRetained i →
      IsTightMeasureSet (range fun j => coordinateLaw c (p.scale j) (F j c) i) := by
  intro Ω _ p F L hex c hc i hi
  obtain ⟨b, hb⟩ := hi
  obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hb
  have ht := (blockPair_tight hB p F L hex c b).map
    (show Continuous (fun e : BlockParameter × BlockPayload => e.1.2 s) by fun_prop)
  apply ht.subset
  rintro _ ⟨j, rfl⟩
  exact ⟨_, mem_range_self j,
    (coordinateLaw_retained hB c hc _ _ (hex.2.1.1 j c) b s hs).symm⟩

end CriticalFK.P1331
