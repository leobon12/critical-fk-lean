import CriticalFK.P1330Outline
import CriticalFK.P574Tight
import InteractingSLE.Foundations.Measure.Tightness

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
namespace CriticalFK.P1330
open I01 P1297

/-- Weak convergence yields tightness in the declared topology; no Polish
instance for that topology is required. -/
theorem tight_of_weak {E : Type} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] [TopologicalSpace.MetrizableSpace E]
    [SecondCountableTopology E] [StandardBorelSpace E]
    (μ : ℕ → Measure E) (ν : Measure E)
    (hμ : ∀ j, IsProbabilityMeasure (μ j)) (hν : IsProbabilityMeasure ν)
    (h : S03.WeakLimit μ ν) : IsTightMeasureSet (range μ) := by
  have hs : ∀ j, IsTightMeasureSet {μ j} := fun j => by
    have := hμ j
    exact P574.tight_singleton (μ j)
  have hsν : IsTightMeasureSet {ν} := by
    have := hν
    exact P574.tight_singleton ν
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  let m : ℕ → ProbabilityMeasure E := fun j => ⟨μ j, hμ j⟩
  let n : ProbabilityMeasure E := ⟨ν, hν⟩
  have ht : Tendsto m cofinite (𝓝 n) := by
    rw [Nat.cofinite_eq_atTop, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    exact h.2.2
  exact P574.tight_of_tendsto m n ht hs hsν

/-- The raw block marginal is unchanged by the Markov completion. -/
theorem completedReference_block (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) :
    (completedReferenceLaw c P).map (fun k => k.1 b) = referenceBlockLaw c b P := by
  have : ∀ b, IsProbabilityMeasure (referenceBlockLaw c b P) := fun b =>
    I01.D7_14_actual_of S13.reference_probability c b P
  have := P562.nuisanceKernel_markov c P
  rw [show (fun k : RawChartKey c => k.1 b) = (Function.eval b) ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_pi_apply b) measurable_fst]
  change ((completedReferenceLaw c P).fst).map (Function.eval b) = _
  rw [completedReferenceLaw, Measure.fst_compProd]
  exact (measurePreserving_eval (fun b => referenceBlockLaw c b P) b).map_eq

/-- The independent tape for a block also retains its original law. -/
theorem completed_adapter (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) :
    ((completedReferenceLaw c P).prod (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw)).map
      (fun z => (z.1.1 b, z.2 b)) = augmentedReferenceLaw c b P := by
  have := completedReference_probability c P
  have := P562.blockSeedsLaw_probability
  rw [show (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) => (z.1.1 b, z.2 b)) =
      Prod.map (fun k => k.1 b) (Function.eval b) from rfl,
    ← Measure.map_prod_map _ _ (measurable_of_countable _) (measurable_pi_apply b),
    completedReference_block,
    (measurePreserving_eval (fun _ : Fin c.blocks => blockSeedsLaw) b).map_eq]
  rfl

/-- The full parameter/payload marginal, including every local-reader output. -/
theorem scalarRecord_block (hB : I01.BlockReadoutBorel) (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (hr : ∀ b, Measurable (r b))
    (b : Fin c.blocks) :
    (scalarRecordLaw c P r).map (fun e => e.2 b) = referencePairLaw c b P (r b) := by
  unfold scalarRecordLaw completedRecordLaw
  have hm : Measurable (fun e : ScalarRecord c => e.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  rw [Measure.map_map hm (scalarRecord_continuous c).measurable,
    Measure.map_map (hm.comp (scalarRecord_continuous c).measurable)
      (P562.recordOf_measurable hB c P r hr)]
  change Measure.map ((fun z : BlockAtom c b × BlockSeeds =>
    (blockParameter z.1 P, blockPayload z.1 z.2 P (r b))) ∘
    (fun z : RawChartKey c × (Fin c.blocks → BlockSeeds) => (z.1.1 b, z.2 b))) _ = _
  rw [← Measure.map_map (hB.1 c b P (r b) (hr b)) (P562.blockAdapter_measurable c b),
    completed_adapter]
  rfl

/-- Every block marginal in the extraction is tight for its original topology. -/
theorem reference_blocks_tight (hB : I01.BlockReadoutBorel) : OnBlockCharts fun p F _ c => ∀ b,
    IsTightMeasureSet (range fun j => referencePairLaw c b (p.scale j) (F j c b)) := by
  intro Ω _ p F L hex c _ b
  obtain ⟨hp, hw⟩ := hex.2.2.1 c b
  exact tight_of_weak _ _ (fun j => by
    have := scalarRecordLaw_probability hB c (p.scale j) (F j c) (hex.2.1.1 j c)
    rw [← scalarRecord_block hB c (p.scale j) (F j c) (hex.2.1.1 j c) b]
    exact (Measure.isProbabilityMeasure_map_iff
      (((measurable_pi_apply b).comp measurable_snd).aemeasurable)).2 inferInstance) hp hw

/-- All block payloads are retained jointly, without requiring their independence. -/
theorem block_marginal_tight (hB : I01.BlockReadoutBorel) :
    OnBlockCharts fun p F _ c => IsTightMeasureSet (range fun j =>
      (scalarRecordLaw c (p.scale j) (F j c)).map Prod.snd) := by
  intro Ω _ p F L hex c hc
  apply InteractingSLE.Prokhorov.isTightMeasureSet_pi
  intro b
  have he (j) : ((scalarRecordLaw c (p.scale j) (F j c)).map Prod.snd).map
      (Function.eval b) = referencePairLaw c b (p.scale j) (F j c b) := by
    rw [Measure.map_map (measurable_pi_apply b) measurable_snd]
    exact scalarRecord_block hB c _ _ (hex.2.1.1 j c) b
  have hr : (fun μ : Measure (Fin c.blocks → BlockParameter × BlockPayload) =>
      μ.map (Function.eval b)) '' (range fun j =>
        (scalarRecordLaw c (p.scale j) (F j c)).map Prod.snd) =
      range (fun j => referencePairLaw c b (p.scale j) (F j c b)) := by
    rw [← range_comp]
    simp only [Function.comp_def, he]
  rw [hr]
  exact reference_blocks_tight hB Ω p F L hex c hc b

end CriticalFK.P1330
