import CriticalFK.S13DefsFiniteReference
import CriticalFK.S13StatementsConditioning
import CriticalFK.S13StatementsFiniteReference
import CriticalFK.S13StatementsDensity
import CriticalFK.S13StatementsStabilization
import CriticalFK.S13StatementsEmbedding
import CriticalFK.S13StatementsArea
import CriticalFK.S13StatementsSpatial
import CriticalFK.S13StatementsUnits
import CriticalFK.S13StatementsGluePieces
import CriticalFK.S13StatementsSelection
import CriticalFK.S13Assembly
import CriticalFK.S13DefsChecks
import CriticalFK.S13StatementsVersions

/-! S13: §7.4, pp.119–128. Proposition targets are not assumed axioms.
These short theorems assemble numbered conclusions from their named steps.
No imported statement-placeholder module is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

theorem L7_13_of : L7_13 := @F08.conditioning_independent_blocks

theorem D7_14_of : D7_14 := reference_probability

theorem D7_14_local_fiber_of : D7_14_local_fiber := by
  unfold D7_14_local_fiber
  intros
  rfl

section Chart
variable {B : ℕ} {X Y S U I G : Type}
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
  [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
  [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]

theorem L7_15_of (D : ChartExperiment B X Y S U I G)
    (hd : U7_4_data D) (hr : L7_15_reconstruction D) : L7_15 D :=
  ⟨hd.1.2.2.2.1, hd.2.2, hr⟩

theorem T7_17_of [StandardBorelSpace X] (D : ChartExperiment B X Y S U I G)
    [IsFiniteMeasure D.actual]
    (hd : U7_4_data D) (hp : L7_15 D) (hs : U7_4_projection_sigma D)
    (hf : U7_4_factorization D) : T7_17 D :=
  wholeTree_assembly D hd hp hs hf
end Chart

theorem L7_16_of {E S Z : Type} [TopologicalSpace E] [MeasurableSpace E]
    [MeasurableSpace S] [MeasurableSpace Z] (D : DensityComparison E S Z)
    (hd : U7_4_density D) (hj : U7_4_joint D) (he : U7_4_exhaustion D) : L7_16 D :=
  ⟨hd, hj, he⟩

theorem L7_18_of {X Ξ C V : Type} [MeasurableSpace X] [MeasurableSpace Ξ]
    [MeasurableSpace C] [MeasurableSpace V]
    (P : Measure ((X × Ξ) × V)) [IsFiniteMeasure P]
    (K : Kernel X V) [IsMarkovKernel K] (select : X × Ξ → C)
    (hm : Measurable select) (hp : L7_18_neutral_profile P K)
    (hn : U7_4_neutral) : L7_18 P K select :=
  ⟨hp, hn X Ξ C V P K select hm hp⟩

theorem P7_19_of {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
    (P : Measure (Y × U)) [IsProbabilityMeasure P]
    (K : Kernel Y U) [IsMarkovKernel K] (hm : P7_19_matched P K) : P7_19 P K := by
  refine ⟨hm, ?_⟩
  intro w hw hzero hfinite
  exact F08.observed_tilt P K hm w hw hzero hfinite

theorem L7_20_of {Ω X C U : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace C] [MeasurableSpace U] {B : ℕ} {W : ℕ → Type}
    (P : Measure Ω) (input : Ω → X) (chart : Ω → C) (payload : Fin B → Ω → U)
    (primary : Fin B → Ω → S12.ObservationArray W)
    (reader : Fin B → X × U → (ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞))
    (reference : Fin B → Kernel (X × C) U)
    (K : Fin B → Kernel X ((ℕ → ℝ≥0∞) × (ℕ → ℝ≥0∞)))
    [∀ b, IsMarkovKernel (K b)]
    (hr : L7_20_readout P input payload primary reader)
    (hp : L7_20_product P input primary K)
    (hm : ∀ᵐ ω ∂P, ∀ b, K b (input ω) =
      (reference b (input ω, chart ω)).map (fun u => reader b (input ω, u))) :
    L7_20 P input chart payload primary reader reference K := ⟨hr, hp, hm⟩

theorem L7_21_of {S U S' U' : Type} [MeasurableSpace S] [MeasurableSpace U]
    [MeasurableSpace S'] [MeasurableSpace U']
    (old : Measure (S × U)) (new : Measure (S' × U'))
    (s : S ≃ᵐ S') (u : U ≃ᵐ U')
    (ha : L7_21_scales) (hr : L7_21_reference old new s u) (hk : L7_21_kernels) :
    L7_21 old new s u := by
  refine ⟨ha, hr, ?_⟩
  intro K hK hdis
  letI := hr.1
  obtain ⟨w, hw, _, hzero, hfinite, hnew⟩ := hr.2.2
  have h := hk S U S' U' old.fst K s u w hw hzero hfinite
  simpa only [← hdis, ← hnew] using h

theorem T7_17_common_of {C Types X Y S U I G : Type} [Countable C] [Countable Types]
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace S]
    [MeasurableSpace U] [MeasurableSpace I] [MeasurableSpace G]
    [StandardBorelSpace U] [Nonempty U] [StandardBorelSpace G]
    (blocks : C → ℕ) (D : (c : C) → ChartExperiment (blocks c) X Y S U I G)
    (localType : (c : C) → Fin (blocks c) → Types)
    (hv : U7_4_common_versions blocks D localType) (ht : ∀ c, T7_17 (D c)) :
    T7_17_common blocks D localType := ⟨hv, ht⟩

end CriticalFK.S13
