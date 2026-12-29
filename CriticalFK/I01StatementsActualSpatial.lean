import CriticalFK.I01DefsActualUnits
import CriticalFK.I01StatementsActualCharts
import CriticalFK.I01DefsCommon

/-! Closed statements for Lemma 7.18, Proposition 7.19, Lemmas 7.20 and 7.21 on the
actual maps (pp. 125--128), for random size and for exactly n edges at once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.I01

/-- Payloads and cuts can be added to every surface, for every Borel family of local
readings, along a subsequence of the sizes, pp.123--126. The finite stages, the input
and the profiles keep their laws. from: BlockExtractionExists (same proof with the
input and the profiles as passive variables), compactness of stable convergence,
S09.P5_18, S13.U7_4_gaussian; for the map with n edges also S13.U7_4_reservoir.
Payloads and cuts read the UNMARKED finite maps with their tapes; among the passive
profiles only those in the chart `finite` read the area marks. -/
def SurfaceBlockExtractionExists : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders), IsSurface κ x → T.Positive → HasSurfaceLimits x T → F.Borel →
    ∃ (r : ℕ → ℕ) (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (L : BlockLimits Ω'),
      StrictMono r ∧ SameRawStages x y r ∧
      y.primary.law.map (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y (T.restrict r) ω)) =
        x.primary.law.map (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) ∧
      IsSurfaceBlocks (κ.restrict r) y (T.restrict r) (fun j => F (r j)) L

/-- The embedded input is a random variable up to null sets, p.125.
from: IsNeutralEmbedding and the measurable, non-Dirac neutral-past marginal.
The latter follows from the finite laws and their continuous tape coordinates.
If the joint map were not a.e. measurable, its pushforward would be Dirac;
its first marginal instead equals the non-Dirac law of the neutral past. -/
def SurfaceInputMeasurable : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
    IsProbabilityMeasure x.primary.law ∧ AEMeasurable (surfaceInput x) x.primary.law

/-- The same for the map with exactly n edges, and for its profiles in all charts,
p.125. from: VariationalMeasurability_repaired, ObservationMeasurability,
measurability of the inverse of a random homeomorphism of the sphere. -/
def SpatialProfilesMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) (T : ℕ → ℝ), IsEarlySpatialExtraction x T →
    IsProbabilityMeasure x.law ∧ Measurable x.limit ∧
      Measurable fun ω (g : ReadChart) => spatialProfiles g x T ω

/-- "Selected using only the embedded input and these auxiliary marks", p.126. Success
of a chart, its cut, the places of its pieces and the covering of K are Borel functions
of the embedded input and the marks. from: TreeChartRead, S08.P5_11, S09.P5_17,
S12.D7_1, HasMosaicLimits, SurfaceBlockLimits (which fixes the cut jointly with X). The
neutrality is not used here; the chart `finite` is excluded, since it reads the area marks. -/
def ChartsFromInput : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
    ∀ c : FiniteChartCode, c.Separable →
      (∃ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S ∧
        ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw,
          (∃ bound, z ∈ stableChartEvent x.primary c bound) ↔ markedInput x z ∈ S) ∧
      (∃ C : SurfaceInput × MosaicMarks → ChartCut c, Measurable C ∧
        ∀ᵐ z ∂allChartMeasure x.primary c, L.cut c z = C (markedInput x z)) ∧
      ∀ g, g ≠ ReadChart.finite → ∀ b : Fin c.blocks,
        (∃ W : SurfaceInput × MosaicMarks → ℕ → ℕ → Bool, Measurable W ∧
          ∀ᵐ z ∂allChartMeasure x.primary c, blockPlaces g x c b z = W (markedInput x z)) ∧
        ∀ K : Set ℂ, IsCompact K → ∃ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S ∧
          ∀ᵐ z ∂allChartMeasure x.primary c, BlockProtects g x c b K z ↔ markedInput x z ∈ S

/-- L7.18, p.126 (S13.L7_18_marks, S13.L7_18). Marks drawn from the embedded input by
any kernel, and any Borel selection from input and marks, leave the conditional law of
all spatial profiles given X unchanged. from: SurfaceInputMeasurable (glue in
I01TopActualSpatial). -/
def L7_18_actual : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsProbabilityMeasure x.primary.law] (T : CostUnits),
    IsSurface κ x → HasSurfaceLimits x T → ∀ g : ReadChart,
    ∀ (Ξ C : Type) [MeasurableSpace Ξ] [MeasurableSpace C]
      (q : Kernel SurfaceInput Ξ) [IsMarkovKernel q] (select : SurfaceInput × Ξ → C),
      Measurable select →
      let primary := x.primary.law.map fun ω => (surfaceInput x ω,surfaceProfiles g x T ω)
      S13.L7_18_marks (F08.extend primary q) primary q ∧
        S13.L7_18 (F08.extend primary q)
          (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law) select

/-- The product rule (7.2) in the form used later, pp.123--127: T7.17, L7.18 and P7.19
together. Given the full embedded input, all marks and the cut of the chart, the
payloads of the blocks are independent, and block b has the law N_{c,b}(S_b,I_b,G_b).
N reads the reference laws only, so it is the SAME for random size and for exactly n
edges; and it reads the target labels as numbered inside each entry. from:
E7_2_actual, P7_19_actual, IsNeutralEmbedding, SurfaceBlockLimits, ChartsFromInput,
L7_15_readers; equivariance of `descendCaller` under order preserving renumbering.
The neutrality is about the finite maps without the three area marks. It applies since
payload, tree and cut read map, tape and start flag only, and the family F of local
readings reads block atoms and block seeds only (`LocalReading`). -/
def E7_2_embedded_actual : Prop :=
  ∀ ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload),
    ∃ N : (c : FiniteChartCode) → Fin c.blocks → Kernel EntryData BlockPayload,
      (∀ c b, IsMarkovKernel (N c b)) ∧
      (∀ c b c' b', SameLocal ⟨c,b⟩ ⟨c',b'⟩ → ρ c b = ρ c' b' → N c b = N c' b') ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
        (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L → L.reference = ρ →
        ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) →
          (∀ b, Measurable (entryData c b)) ∧
          ∀ bound : ℕ, ∀ A : Set ((SurfaceInput × MosaicMarks) × ChartCut c), MeasurableSet A →
          ∀ V : Fin c.blocks → Set BlockPayload, (∀ b, MeasurableSet (V b)) →
            limitChartMeasure x.primary c bound
                {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
              ∫⁻ z in {z | (markedInput x z,L.cut c z) ∈ A}, ∏ b, N c b (entryData c b (L.cut c z)) (V b)
                ∂limitChartMeasure x.primary c bound

/-- `IsChartReaders` for the charts with a reservoir. The maps with n edges are read only there: without a
reservoir one block may contain the whole area, and its law is singular to that of random size. -/
def IsReservoirReaders {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (R : ChartReaders) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → (∀ b, Measurable (scaleParameter c b)) ∧
    (∀ b, Measurable (R.project c b)) ∧ Measurable (R.reconstruct c) ∧ Measurable (R.read c) ∧
    ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound,
      let trees := fun b => (L.cut c z).2.2 (some b)
      let input := ((p.limit z.1).tree, (L.cut c z).1)
      (∀ b, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1) ∧
      (∀ b, R.project c b ((L.actual c b z).2, (L.cut c z).2.1 (some b)) = trees b) ∧
      R.reconstruct c (outsideOf c (L.cut c z), trees) = input ∧
      R.read c input = (outsideOf c (L.cut c z), trees)

/-- One family of Borel maps of Lemma 7.15 for a pair of random size and the maps with
n edges (these on the charts with a reservoir) on the same scales. from: the proof of L7_15_readers (the maps come from a
countable list of finite tests, and both limits satisfy the same tests). -/
def UnitReaders : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale →
    ∃ R, IsChartReaders x.primary L R ∧ IsReservoirReaders y.primary N R

/-- P7.19, pp.126--127 (S13.P7_19). For the maps with exactly n edges the law of tree,
chart and payloads satisfies the product rule with the reference versions of the maps
of random size on the same scales, also after every change of density by the input.
from: T7_17_actual, UnitReaders, S13.U7_4_reservoir, S13.U7_4_volume,
S13.P7_19_cylinder and P7_19_success on fresh jump interiors, S03.L3_2, S03.E3_8,
S09.P5_18, S09.C5_19, S13.P7_19_of. HasReservoir retains the unexamined
positive-size hole required on p.126; whole-sphere retained charts are excluded. -/
def P7_19_actual : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale →
    ∀ R, IsChartReaders x.primary L R → IsReservoirReaders y.primary N R →
      ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → ∀ bound : ℕ,
        S13.P7_19 (treeChartLaw y.primary N c bound) (chartExperiment x.primary L R c bound).productKernel

/-- P7.19, last clause of its first sentence, p.126: "including after removing Palm
weights". The exactly sized map without a central loop has the conditional profile laws
of its companion, at almost every limit sphere with its colour bit (K47: both laws are given sphere AND bit; the bit of
the companion is a function of its embedded input). from: HasUnitCompanion,
SpatialProfilesMeasurable (glue in I01TopActualSpatial). -/
def P7_19_early_actual : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω) [IsFiniteMeasure x.law] (T : ℕ → ℝ),
    IsEarlySpatialExtraction x T →
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (y : RawSurfaceData Ω') (c : Ω → Bool) (c' : S09.SphereMarked → Bool),
      IsSurface (.unit x.index) y ∧ HasSurfaceLimits y (sizeUnits T x.index) ∧ Measurable c ∧ Measurable c' ∧
      ∃ _ : IsFiniteMeasure y.primary.law, ∀ᵐ s ∂x.law.map (fun ω => (x.limit ω,c ω)),
        condDistrib (fun ω (g : ReadChart) => surfaceProfiles g y (sizeUnits T x.index) ω)
            (fun ω => ((y.sphere ω).1,c' (y.sphere ω))) y.primary.law s =
          condDistrib (fun ω (g : ReadChart) => spatialProfiles g x T ω) (fun ω => (x.limit ω,c ω)) x.law s

/-- L7.20 readout, pp.127--128 (S13.L7_20_readout, S14.SpatialCoding, SpatialCoverage,
SpatialCofinality). One Borel reading of raw blocks serves all tests, all units, both
charts of the sphere and both kinds of maps: the buffered profiles of all tests in K
are Borel functions of the local signature and the payload of the block which covers K.
from: S12.L7_4, L7_6_retention_actual, P7_9, S13.U7_4_envelope, L7_15_dense_actual,
HasMosaicLimits, SurfaceBlockLimits; monotonicity of extremal length in the family. -/
def L7_20_readout_actual : Prop := ∃ Φ : UnitReading, IsProfileReading Φ

/-- L7.20 kernels, pp.127--128 (last clause of S13.L7_20). The conditional law of all
profiles in K given X is a function of the local signature of a block which covers K.
The function reads the reference laws only: it is the same for random size and for
exactly n edges, and for all pairs (chart, block) of one local type. from:
E7_2_embedded_actual, L7_20_readout_actual, L7_18_actual, ChartsFromInput; for the local
type also: `referenceBlockLaw` is the same under SameLocal (equal recipes), and
SurfaceBlockExtractionExists with a reading Φ which depends on the local type only. -/
def L7_20_kernels_actual : Prop :=
  ∀ Φ : UnitReading, IsProfileReading Φ → ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
    ∀ ρ : (c : FiniteChartCode) → Fin c.blocks → Measure (BlockParameter × BlockPayload),
      ∃ Q : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Q ∧
        ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
          [IsFiniteMeasure x.primary.law] (T : CostUnits) (L : BlockLimits Ω),
          IsSurfaceBlocks κ x T (stageReaders Φ T) L → L.reference = ρ →
          ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b, ∀ᵐ z ∂allChartMeasure x.primary c,
            BlockProtects g x c b K z →
              condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
                  x.primary.law (surfaceInput x z.1) =
                Q (localSignature g x L c b z)

/-- L7.20 products, pp.127--128 (S13.L7_20_product, S14.SpatialProduct). Given the
embedded input, the profiles of all tests in disjoint protected balls are independent.
from: L7_20_readout_actual, E7_2_embedded_actual, ChartsFromInput, L7_18_actual,
L7_6_retention_actual, SurfaceBlockExtractionExists. -/
def L7_20_product_actual : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsFiniteMeasure x.primary.law] (T : CostUnits),
    IsSurface κ x → T.Positive → HasSurfaceLimits x T → ∀ g, g ≠ ReadChart.finite →
      S16.ProductsGiven x.primary.law (surfaceInput x)
        (fun ω i => restrictProfiles (protectedBall i) (surfaceProfiles g x T ω))
        disjointProtectedBalls

/-- L7.21, p.128 (S13.L7_21, S14.L7_21). The reference limits of the same raw blocks
on two scales of ratio r are changes of density by the parameter, after the explicit
change of units; hence their kernels agree. The reading of costs is the same raw
reading. from: D7_14_actual, S13.L7_21_scales, S13.U7_4_gaussian, S13.L7_21_kernels,
S14.FixedUnitRatios, S14.RawReferenceUnitDensity; glue S13.L7_21_of. -/
def L7_21_actual : Prop :=
  ∀ (P P' : ℕ → ℝ) (r : ℝ), 0 < r → Tendsto P atTop atTop → Tendsto P' atTop atTop →
    Tendsto (fun j => P' j / P j) atTop (𝓝 r) → ∀ F : LocalReaders, F.Borel →
    ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks)
      (old new : Measure (BlockParameter × BlockPayload)),
      S03.WeakLimit (fun j => referencePairLaw c b (P j) (F j c b)) old →
      S03.WeakLimit (fun j => referencePairLaw c b (P' j) (F j c b)) new →
      ∃ (s : BlockParameter ≃ᵐ BlockParameter) (u : BlockPayload ≃ᵐ BlockPayload),
        (∀ v, s v = convertParameter r v) ∧ (∀ v, u v = convertPayload r v) ∧
        S13.L7_21 old new s u

/-- L7.21 for the profile kernels, p.128: with common cost units the kernel at a
signature is the kernel of the other scale at the converted signature. No scale
invariance of the passage law is used. from: L7_21_actual, L7_20_kernels_actual,
E7_2_embedded_actual, the covariance clause of ReadsProfiles. -/
def L7_21_kernels_actual : Prop :=
  ∀ (κ κ' : SurfaceKind) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω']
    (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') [IsFiniteMeasure x.primary.law]
    [IsFiniteMeasure y.primary.law] (Φ : UnitReading) (T : CostUnits) (L : BlockLimits Ω)
    (N : BlockLimits Ω') (r : ℝ), IsProfileReading Φ →
    IsSurfaceBlocks κ x T (stageReaders Φ T) L → IsSurfaceBlocks κ' y T (stageReaders Φ T) N →
    0 < r → Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 r) →
    ∀ g, g ≠ ReadChart.finite → ∀ K : Set ℂ, IsCompact K →
      ∃ Q Q' : Kernel LocalSignature SurfaceProfiles, IsMarkovKernel Q ∧ IsMarkovKernel Q' ∧
        (∀ σ, Q' (convertSignature r σ) = Q σ) ∧
        (∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b, ∀ᵐ z ∂allChartMeasure x.primary c,
          BlockProtects g x c b K z →
            condDistrib (fun ω => restrictProfiles K (surfaceProfiles g x T ω)) (surfaceInput x)
              x.primary.law (surfaceInput x z.1) = Q (localSignature g x L c b z)) ∧
        ∀ c : FiniteChartCode, c.Separable → (∀ n, κ' = .unit n → c.HasReservoir) → ∀ b, ∀ᵐ z ∂allChartMeasure y.primary c,
          BlockProtects g y c b K z →
            condDistrib (fun ω => restrictProfiles K (surfaceProfiles g y T ω)) (surfaceInput y)
              y.primary.law (surfaceInput y z.1) = Q' (localSignature g y N c b z)

end CriticalFK.I01
