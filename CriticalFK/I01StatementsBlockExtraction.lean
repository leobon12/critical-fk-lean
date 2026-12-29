import CriticalFK.I01DefsBlockExtraction
import CriticalFK.I01StatementsChartCompiler

/-! Closed obligations for the actual intrinsic reference experiment. The
finite maps, exact fibers, decorations, tapes and readout functions are fixed.
No general ReferenceRecipe or ChartExperiment is an input here. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- D7.14 readouts, pp.120--122. from: DiskEncoding, FiniteFanRealization,
MosaicMeasurability, D7_14_actual, ReferenceDecorationNormalization.
This also prevents Measure.map from using its nonmeasurable fallback. -/
def BlockReadoutBorel : Prop :=
  (∀ c b P r, Measurable r → Measurable (fun z : BlockAtom c b × BlockSeeds =>
    (blockParameter z.1 P,blockPayload z.1 z.2 P r))) ∧
  ∀ c b P r, Measurable r → Measurable (fun z : PalmSample × MosaicMarks =>
    actualBlockPair c b z.1 P z.2 r)

/-- D7.14 augmented probability, pp.120--122. from: D7_14_actual,
BlockReadoutBorel, independent uniform tapes. -/
def BlockReferenceProbability : Prop :=
  ∀ c b P r, Measurable r → IsProbabilityMeasure (referencePairLaw c b P r)

/-- Marking localization, pp.123--124. from: ChartCodeMeasurable,
MosaicMeasurability, finite counting measure on fixed-length bounded lists.
The bound is allowed to depend on the fixed chart; this is not a uniform
normalization of counting marks. -/
def ChartMarkingFinite : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    IsMarkedPrimaryExtraction p → ∀ c bound j,
      NullMeasurableSet (finiteChartEvent p c bound j) (p.law.prod mosaicMarkLaw) ∧
      IsFiniteMeasure (finiteChartMeasure p c bound j)

/-- D7.14-extraction, pp.120--122, actual countable family. from:
BlockReadoutBorel, BlockReferenceProbability, U7_4_gaussian, P5_11, P5_17,
L7_2_joint, compatible-route tightness. The dependent local-type index is
exactly (chart code, block), and all types use the same subsequence. -/
def D7_14_extraction_actual : Prop :=
  ∀ P : ℕ → ℝ, (∀ j, 1 < P j) → Tendsto P atTop atTop → ∀ F : LocalReaders, F.Borel →
    ∃ (r : ℕ → ℕ)
      (μ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload)),
      StrictMono r ∧ ∀ c b, IsProbabilityMeasure (μ c b) ∧
        S03.WeakLimit (fun j => referencePairLaw c b (P (r j)) (F (r j) c b)) (μ c b)

/-- Common intrinsic block extraction, pp.124--128. from:
D7_14_extraction_actual, ChartMarkingFinite, FiniteChartCompilation,
L7_2_joint, S09.P5_18, S10.P6_7_stabilization,
DecoratedDiagonal, stable-chart localization tightness.
A NEW probability space is permitted. SameRawStages retains each whole
finite marked stage jointly with its sphere and comparison maps. This is
not an almost-sure subsequence assertion on an arbitrary original space. -/
def BlockExtractionExists : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (F : LocalReaders), F.Borel →
    IsRawChartExtraction x → ∃ (r : ℕ → ℕ), StrictMono r ∧
        ∃ (Ω' : Type) (m : MeasurableSpace Ω') (y : @RawSurfaceData Ω' m)
          (L : BlockLimits Ω'),
          @IsRawChartExtraction Ω' m y ∧ @SameRawStages Ω Ω' _ m x y r ∧
          @IsBlockExtraction Ω' m y.primary (F ∘ r) L

/-- D7.14 fixed extracted version, pp.120--125. from: BlockExtractionExists.
This is projection from the extraction predicate, with no new subsequence. -/
def ReferenceBlocksOnExtraction : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (L : BlockLimits Ω), IsBlockExtraction p F L → ReferenceBlockLimits p F L

theorem ReferenceBlocksOnExtraction_of : ReferenceBlocksOnExtraction :=
  fun _ _ _ _ _ h => h.2.2.1

end CriticalFK.I01
