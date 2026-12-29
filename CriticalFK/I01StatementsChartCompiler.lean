import CriticalFK.I01DefsBlockSamples
import CriticalFK.I01DefsChartCompiler
import CriticalFK.I01DefsChartReadouts
import CriticalFK.I01StatementsReferenceAnalysis
import CriticalFK.S13Assembly

/-! The finite normal-form repair and the actual, fully instantiated reference
sampler. The compiler existence target is not an assumption of the reader. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Finite-chart measurability, pp.112--120. from: FiniteFanRealization,
MosaicMeasurability, exact finite occurrence comparisons. The code reads the
placed cells, so the placement must be measurable in the sample: this is the
clause of `IsRawChartExtraction` which `IsMarkedPrimaryExtraction` lacks. -/
def ChartCodeMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ h j, ∀ c : FiniteChartCode,
        NullMeasurableSet {z : Ω × MosaicMarks |
            retainedChartCode x.primary b j z.1 h z.2 = c}
          (x.primary.law.prod mosaicMarkLaw)

/-- No limiting piece merely touches a protected set at this sample: a piece which meets the
set meets its interior. Without it a piece may flicker at the edge of the set, and the groups of
the finite chart code have no final value.
The protected sets are chosen by the user, who may enlarge them a little: all but countably many
radii are good at almost every sample (`P865.clean_radii`, `P865.exists_clean`). -/
def CleanAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ}
    (b : S12.PrivateBuffers B ST1.Sphere) (ω : Ω) : Prop :=
  ∀ h, ∀ᵐ m ∂mosaicMarkLaw, eventuallyAdmissible p ω h m →
    ∀ i < (mosaicRequests h).length, ∀ a : Fin B,
      ((limitRetention p b ω h m).pieces i ∩ b.protection a).Nonempty →
        ((limitRetention p b ω h m).pieces i ∩ interior (b.protection a)).Nonempty

/-- Complete-partition normal form, pp.112--116. from: L7_6,
FiniteFanRealization, D7_7, U7_6a, HasMosaicLimits, birth-key consistency.
The positive support is part of the CONCLUSION. An unsuccessful compiler is
not silently excluded from an otherwise vacuous chart law. The sample must be clean for the
protected sets; nothing else is asked of them. Stated once for maps of random
size and for maps with exactly n edges (K36, P1629): the proof reads clauses which both extractions have. -/
def FiniteChartCompilation : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
    (IsPrimaryExtraction p ∨ ∃ n, IsUnitPrimaryExtraction n p) → HasMosaicLimits p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere),
      b.Separated → ∀ᵐ ω ∂p.law, CleanAt p b ω → ∃ h : ℕ, ∃ E : Set MosaicMarks,
        MeasurableSet E ∧ S12.positiveChartSupport mosaicMarkLaw E ∧
        ∀ m ∈ E, ∃ c : FiniteChartCode, c.Compilable ∧ c.Absorbs ∧
          (limitRetention p b ω h m).Complete b ∧
          (∀ a, b.protection a ⊆ retentionRegion (limitRetention p b ω h m) a) ∧
          ∀ᶠ j in atTop,
            (finiteRetention p b j ω h m).Complete b ∧
            finiteProtectionCovered p b j ω h m ∧
            c.Realized (p.finite j ω) (p.scale j) m ∧
            retainedChartCode p b j ω h m = c

/-- The support of the compiled charts is null measurable, pp.112--120; without this
`compiledChartLaw` could charge marks outside of its support. from: the proof of
ChartCodeMeasurable (it reads the primary data only), HasMosaicLimits, measurability of
spatial upper limits. -/
def RetainedChartMeasurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarkedPrimaryExtraction p →
    HasMeasurableCharts p → ∀ B (b : S12.PrivateBuffers B ST1.Sphere), b.Separated →
      ∀ c : FiniteChartCode,
        NullMeasurableSet {z : Ω × MosaicMarks | RetainedChart p b c z} (p.law.prod mosaicMarkLaw)

/-- E7.1, pp.115--116, semantic part omitted by the generic compiler identity.
from: RowCompiles; no probability or lattice claim is used. -/
def E7_1_actual : Prop := ∀ c : FiniteChartCode, c.Compilable →
  ∀ x P m, c.Realized x P m → ∀ b : Fin c.blocks, ∀ i : Fin (c.dim b),
    slotRowValue c.key x P m c.rows[b][i] =
      some ((compiledProgram c).eval
        (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e b i)

/-- Step decorations in D7.14, p.120. from: S03 critical disk normalization,
S08 E5.1 marked/raw factorization. Zero-probability increments are excluded. -/
def ReferenceDecorationNormalization : Prop :=
  ∀ a : S08.RawMove, 0 < S08.moveWeight S03.cStar S03.f S03.gTilde a →
    (∑' z : StepDecoration, stepDecorationMass a z) = 1

/-- D7.14, pp.120--121, actual finite sampler. from: D7_14.
This includes the documented cemetery for invalid syntax; its exclusion on
supported fibers is the separate D7.14-fiber obligation. -/
def D7_14_actual : Prop := ∀ (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ),
  IsProbabilityMeasure (chartReferenceLaw c b P)

/-- D7.14-local-fiber, p.120. from: D7_14_local_fiber.
The exact image lattice and local discrepancies are literally the arguments
of the owner recipe; no further choice of a fiber remains. -/
def D7_14_actual_fiber : Prop :=
  ∀ (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ)
    (a : ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length),
    S13.completionLaw (chartReferenceRecipe c b) P a =
      S13.fiberLaw (localReferenceFiber (compiledProgram c).compile b
        (compiledLayout c b) a) P 1 0

theorem E7_1_actual_of : E7_1_actual := compiledProgram_exact

theorem D7_14_actual_fiber_of : D7_14_actual_fiber := by
  intro c b P a
  rfl

theorem D7_14_actual_of (h : D7_14) : D7_14_actual := by
  intro c b P
  exact (h _ _ _ (chartReferenceRecipe c b) P).2.2.2.2.2.1

end CriticalFK.I01
