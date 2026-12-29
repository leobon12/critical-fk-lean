import CriticalFK.P551Topology
import InteractingSLE.Foundations.Measure.Tightness

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

/-- A countable family of tight probability sequences has one common subsequence. -/
theorem countable_diagonal {ι E : Type} [Countable ι]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    [TopologicalSpace.PseudoMetrizableSpace E] [TopologicalSpace.SeparableSpace E]
    (ν : ι → ℕ → ProbabilityMeasure E)
    (ht : ∀ i, IsTightMeasureSet (range fun j => (ν i j : Measure E))) :
    ∃ (r : ℕ → ℕ) (μ : ι → ProbabilityMeasure E), StrictMono r ∧
      ∀ i, Tendsto (fun j => ν i (r j)) atTop (𝓝 (μ i)) := by
  have hc : ∀ i, IsCompact (closure (range (ν i))) := by
    intro i
    apply isCompact_closure_of_isTightMeasureSet
    convert ht i using 1
    ext m
    simp
  obtain ⟨μ, -, r, hr, hμ⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := fun j i => ν i j) (fun j => by
      intro i hi
      exact subset_closure (mem_range_self j))
  exact ⟨r,μ,hr,fun i => (continuous_apply i).continuousAt.tendsto.comp hμ⟩

/-- Topological probability convergence implies the statement-file weak limit. -/
theorem weakLimit_of_probability_tendsto {E : Type} [TopologicalSpace E]
    [MeasurableSpace E] [OpensMeasurableSpace E]
    {ν : ℕ → ProbabilityMeasure E} {μ : ProbabilityMeasure E}
    (h : Tendsto ν atTop (𝓝 μ)) :
    S03.WeakLimit (fun j => (ν j : Measure E)) (μ : Measure E) := by
  refine ⟨fun _ => inferInstance, inferInstance, ?_⟩
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h

/-- The full reference laws, indexed by the actual dependent local type. -/
def ReferenceTight : Prop :=
  ∀ (P : ℕ → ℝ), (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∀ (F : LocalReaders), F.Borel → ∀ c b,
      IsTightMeasureSet (range fun j => referencePairLaw c b (P j) (F j c b))

theorem reference_diagonal (hp : I01.BlockReferenceProbability) (ht : ReferenceTight)
    (P : ℕ → ℝ) (hP : ∀ j, 0 < P j) (hlim : Tendsto P atTop atTop)
    (F : LocalReaders) (hF : F.Borel) :
    ∃ (r : ℕ → ℕ)
      (μ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload)),
      StrictMono r ∧ ∀ c b, IsProbabilityMeasure (μ c b) ∧
        S03.WeakLimit (fun j => referencePairLaw c b (P (r j)) (F (r j) c b)) (μ c b) := by
  let ν : (Σ c : FiniteChartCode, Fin c.blocks) → ℕ →
      ProbabilityMeasure (BlockParameter × BlockPayload) :=
    fun i j => ⟨referencePairLaw i.1 i.2 (P j) (F j i.1 i.2),hp _ _ _ _ (hF _ _ _)⟩
  obtain ⟨r,μ,hr,hμ⟩ := countable_diagonal ν (fun i => ht P hP hlim F hF i.1 i.2)
  refine ⟨r,fun c b => (μ ⟨c,b⟩ : Measure (BlockParameter × BlockPayload)),hr,?_⟩
  intro c b
  exact ⟨inferInstance,weakLimit_of_probability_tendsto (hμ ⟨c,b⟩)⟩

theorem reference_extraction_of_tight (hp : I01.BlockReferenceProbability)
    (ht : ReferenceTight) : I01.D7_14_extraction_actual := by
  intro P hP hlim F hF
  exact reference_diagonal hp ht P (fun j => lt_trans zero_lt_one (hP j)) hlim F hF

end CriticalFK.P551
