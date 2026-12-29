import CriticalFK.P591Direction
import CriticalFK.I01StatementsActualSpatial
import CriticalFK.I01StatementsCoupling

/-! The corrected text of the cut of a chart and `I01.ChartsFromInput` for an
arbitrary reader of the finite cut. For the reader `I01.finiteChartCut` this is the statement of the file,
word for word (`chartsWith_current`, by `Iff.rfl`); for `finiteChartCut'` it is the corrected statement. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P591
open I01

/-- `I01.blockEntry` with the corrected terminal. -/
def blockEntry' (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) : Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  if (blockDisks (actualBlockAtom c b x P m)).length ≤ i then none else
    let d := blockDiskAt (actualBlockAtom c b x P m) i
    if d.2.1 then do
      let s ← (compiledLayout c b).sweeps[d.2.2.1]?
      let p ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
      sweepEntry x p d.2.2.2
    else do
      let t ← (compiledLayout c b).terminals[d.2.2.1]?
      let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
      terminalEntry' x p

/-- `I01.nuisanceEntry` with the corrected terminal. -/
def nuisanceEntry' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let (j,k) := Nat.unpair i
  if ∃ g ∈ c.groups, j ∈ g then none else do
    let p ← (finiteMosaicPieces x P c.key.requests m)[j]?
    match p.request with
    | .terminal _ _ => if k = 0 then terminalEntry' x p else none
    | .sweep _ _ _ => (((List.range p.events.length).filterMap (sweepEntry x p)).mergeSort
        (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[k]?
    | _ => none

def cutEntry' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (FanCaller (ST1.representative x.2.1.1.1))
  | some b, i => blockEntry' c b x P m i
  | none, i => nuisanceEntry' c x P m i

/-- `I01.finiteChartCut`, corrected: the terminals have no direction of their own, and the mode of a
terminal keeps the sign of the caller which was stopped. -/
def finiteChartCut' (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ChartCut c :=
  (finiteScales c x P m,
    fun b i => signedMode (cutSign c x P m b i)
      (((cutEntry' c x P m b i).map (callerMode x.2.1)).getD freshMode),
    fun b i => ((cutEntry' c x P m b i).map
      (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary)

/-- A reader of the finite cut. -/
abbrev CutReader := (c : FiniteChartCode) → PalmSample → ℝ → MosaicMarks → ChartCut c

/-- `I01.ChartCutBorel` for the reader G. -/
def CutBorelWith (G : CutReader) : Prop :=
  ∀ c P, Measurable (fun z : PalmSample × MosaicMarks => G c z.1 P z.2)

section Extraction
variable {Ω : Type} [MeasurableSpace Ω]

/-- `I01.finiteJointAt` for the reader G. -/
def jointWith (G : CutReader) (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (j : ℕ) (z : Ω × MosaicMarks) : BlockJoint c :=
  (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)),
    (fun b => actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)),
    G c (p.finite j z.1) (p.scale j) z.2)

/-- `I01.ActualBlockLimits` for the reader G. -/
def ActualWith (G : CutReader) (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  (∀ c b, Measurable (L.actual c b)) ∧ (∀ c, Measurable (L.cut c)) ∧
  ∀ c bound,
    NullMeasurableSet (stableChartEvent p c bound) (p.law.prod mosaicMarkLaw) ∧
    IsFiniteMeasure (limitChartMeasure p c bound) ∧
    (∀ j, IsFiniteMeasure (finiteChartMeasure p c bound j)) ∧
    S03.WeakLimit (fun j => (finiteChartMeasure p c bound j).map (jointWith G p F c j))
      (limitChartJoint p L c bound) ∧
    ∀ A : Set PrimaryReading, MeasurableSet A →
      S03.WeakLimit
        (fun j => ((finiteChartMeasure p c bound j).restrict (primaryReading p ⁻¹' A)).map
          (jointWith G p F c j))
        (((limitChartMeasure p c bound).restrict (primaryReading p ⁻¹' A)).map
          (limitJointAt p L c))

/-- `I01.SurfaceBlockLimits` for the reader G. -/
def SurfaceWith (G : CutReader) (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
    (L : BlockLimits Ω) : Prop :=
  ∀ c bound, ∀ A : Set MarkedReading, MeasurableSet A →
    S03.WeakLimit
      (fun j => ((finiteChartMeasure x.primary c bound j).restrict (markedReading x T ⁻¹' A)).map
        (jointWith G x.primary F c j))
      (((limitChartMeasure x.primary c bound).restrict (markedReading x T ⁻¹' A)).map
        (limitJointAt x.primary L c))

/-- `I01.IsSurfaceBlocks` for the reader G. -/
def BlocksWith (G : CutReader) (κ : SurfaceKind) (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  IsSurface κ x ∧ T.Positive ∧ HasSurfaceLimits x T ∧ F.Borel ∧
  ReferenceBlockLimits x.primary F L ∧ ActualWith G x.primary F L ∧ SurfaceWith G x T F L

end Extraction

/-- `I01.ChartsFromInput` for the reader G. -/
def ChartsWith (G : CutReader) : Prop :=
  ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), BlocksWith G κ x T F L →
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

/-- The corrected statement. -/
def ChartsFromInput' : Prop := ChartsWith finiteChartCut'

/-- The corrected text of the named step `I01.ChartCutBorel`. -/
def ChartCutBorel' : Prop := CutBorelWith finiteChartCut'

theorem chartsWith_current : ChartsWith finiteChartCut ↔ I01.ChartsFromInput := Iff.rfl
theorem cutBorelWith_current : CutBorelWith finiteChartCut ↔ I01.ChartCutBorel := Iff.rfl

end CriticalFK.P591
#print axioms CriticalFK.P591.chartsWith_current
