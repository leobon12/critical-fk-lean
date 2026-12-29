import CriticalFK.P1300Rules

/-! P1300. Second part of the chain with the readers as parameters: from the chart event to the
raw key, both laws and the comparisons. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P1300.At
open I01

variable (R : Rules)

def finiteChartEvent {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Set (Ω × MosaicMarks) :=
  {z | boundedChartMarks c bound z.2 ∧
    (Realized R c) (p.finite j z.1) (p.scale j) z.2}

def finiteChartMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict (finiteChartEvent R p c bound j)

def stableChartEvent {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound : ℕ) : Set (Ω × MosaicMarks) :=
  {z | ∀ᶠ j in atTop, z ∈ finiteChartEvent R p c bound j}

def scaleParameter (c : FiniteChartCode) (b : Fin c.blocks) (s : ChartScales) : BlockParameter :=
  let row (q : SlotRowQuery) := (compiledRow R c q).compile.macroscopic (fun i => s.1 i)
  let values := (List.ofFn fun i : Fin (c.dim b) => row c.rows[b][i]) ++
    ((compiledLayout c b).sweeps.map s.2.1) ++
    ((compiledLayout c b).chunks.map fun j => row (.outer j))
  (fun i => values[i]?.getD 0, fun k => match (compiledLayout c b).sweeps[k]? with
    | some i => s.2.2 i
    | none => stepWordPath 0 [])

def blockEntry (c : FiniteChartCode) (b : Fin c.blocks) (x : PalmSample) (P : ℝ)
    (m : MosaicMarks) (i : ℕ) : Option (FanCaller (ST1.representative x.2.1.1.1)) :=
  if (blockDisks (actualBlockAtom R c b x P m)).length ≤ i then none else
    let d := blockDiskAt (actualBlockAtom R c b x P m) i
    if d.2.1 then do
      let s ← (compiledLayout c b).sweeps[d.2.2.1]?
      let p ← pieceWithSweep (finiteMosaicPieces x P c.key.requests m) s
      sweepEntry x p d.2.2.2
    else do
      let t ← (compiledLayout c b).terminals[d.2.2.1]?
      let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
      terminalEntry x p

def cutEntry (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (FanCaller (ST1.representative x.2.1.1.1))
  | some b, i => blockEntry R c b x P m i
  | none, i => nuisanceEntry c x P m i

def cutSign (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    Option (Fin c.blocks) → ℕ → Option (Bool × Bool)
  | some b, i =>
    if (blockDisks (actualBlockAtom R c b x P m)).length ≤ i then none else
      let d := blockDiskAt (actualBlockAtom R c b x P m) i
      if d.2.1 then none else do
        let t ← (compiledLayout c b).terminals[d.2.2.1]?
        let p ← (finiteMosaicPieces x P c.key.requests m)[t]?
        terminalSign x p
  | none, i =>
    if (∃ g ∈ c.groups, i.unpair.1 ∈ g) ∨ i.unpair.2 ≠ 0 then none else do
      let p ← (finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?
      terminalSign x p

def finiteChartCut (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ChartCut c :=
  (finiteScales c x P m,
    fun b i => signedMode (cutSign R c x P m b i)
      (((cutEntry R c x P m b i).map (callerMode x.2.1)).getD freshMode),
    fun b i => ((cutEntry R c x P m b i).map
      (fun d => callerTree x.2.1 d P (pairAreaUnit P))).getD S12.emptyPrimary)

def finiteJointAt {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (j : ℕ) (z : Ω × MosaicMarks) : BlockJoint c :=
  (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)),
    (fun b => actualBlockPair R c b (p.finite j z.1) (p.scale j) z.2 (F j c b)),
    finiteChartCut R c (p.finite j z.1) (p.scale j) z.2)

def finiteChartJoint {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (BlockJoint c) :=
  (finiteChartMeasure R p c bound j).map fun z =>
    (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)),
      (fun b => actualBlockPair R c b (p.finite j z.1) (p.scale j) z.2 (F j c b)),
      finiteChartCut R c (p.finite j z.1) (p.scale j) z.2)

def limitChartMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound : ℕ) : Measure (Ω × MosaicMarks) :=
  (p.law.prod mosaicMarkLaw).restrict (stableChartEvent R p c bound)

def limitChartJoint {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (L : BlockLimits Ω) (c : FiniteChartCode) (bound : ℕ) : Measure (BlockJoint c) :=
  (limitChartMeasure R p c bound).map fun z =>
    ((p.limit z.1).tree,fun b => L.actual c b z,L.cut c z)

def ReferenceBlockLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  ∀ c b, IsProbabilityMeasure (L.reference c b) ∧
    S03.WeakLimit (fun j => referencePairLaw R c b (p.scale j) (F j c b)) (L.reference c b)

def ActualBlockLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  (∀ c b, Measurable (L.actual c b)) ∧ (∀ c, Measurable (L.cut c)) ∧
  ∀ c bound,
    NullMeasurableSet (stableChartEvent R p c bound) (p.law.prod mosaicMarkLaw) ∧
    IsFiniteMeasure (limitChartMeasure R p c bound) ∧
    (∀ j, IsFiniteMeasure (finiteChartMeasure R p c bound j)) ∧
    S03.WeakLimit (finiteChartJoint R p F c bound) (limitChartJoint R p L c bound) ∧
    ∀ A : Set PrimaryReading, MeasurableSet A →
      S03.WeakLimit
        (fun j => ((finiteChartMeasure R p c bound j).restrict (primaryReading p ⁻¹' A)).map
          (finiteJointAt R p F c j))
        (((limitChartMeasure R p c bound).restrict (primaryReading p ⁻¹' A)).map
          (limitJointAt p L c))

def IsBlockExtraction {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (F : LocalReaders) (L : BlockLimits Ω) : Prop :=
  IsMarkedPrimaryExtraction R p ∧ (F.Borel ∧ HasMeasurableCharts p) ∧ ReferenceBlockLimits R p F L ∧ ActualBlockLimits R p F L

def OnBlockCharts (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → LocalReaders →
    BlockLimits Ω → FiniteChartCode → Prop) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω),
    IsBlockExtraction R p F L → ∀ c : FiniteChartCode, (Separable R c) → S p F L c

def completionFiber (c : FiniteChartCode) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) : Set (F07.IntVec c.firsts) :=
  {Y | ∀ b, (compiledProgram R c).eval Y
    (fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j) b = (a b).1.2}

def nuisanceMass (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (n : NuisanceStage c) : ℝ≥0∞ :=
  (∏ j, if c.chunkRetained j then (if n.1 j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(n.1 j : ℝ) ^ 2 / (2 * P)))) *
  S13.fiberMass (completionFiber R c a n.1) P 1 0 n.2.1 *
  ∏ i, if c.sweepRetained i.val then (if n.2.2 i = [] then 1 else 0) else
    if wordEndpoint (n.2.2 i) = (firstValue c n.2.1 (.sweepLeft i), firstValue c n.2.1 (.sweepRight i))
    then S13.positiveCountMass (F05.peelingTime P) (n.2.2 i).length *
      ((n.2.2 i).map fun z => ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod
    else 0

def nuisanceLaw (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : Measure (NuisanceStage c) :=
  S13.normalizeOr (0,0,fun _ => []) (S13.atomicLaw (nuisanceMass R c P a))

def completedReferenceLaw (c : FiniteChartCode) (P : ℝ) : Measure (RawChartKey c) :=
  (Measure.pi fun b => referenceBlockLaw R c b P) ⊗ₘ S13.kernelOrZero (nuisanceLaw R c P)

def rawChartKey (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : RawChartKey c :=
  (fun b => actualBlockAtom R c b x P m,
    fun j => if c.chunkRetained j then 0 else (chartCoordinates c.key x P m).e j,
    (chartCoordinates c.key x P m).Y,
    fun i => if c.sweepRetained i.val then [] else
      (actualSweep x P c.key.requests m i.val).map Prod.fst)

def finiteKey {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (j : ℕ) (z : Ω × MosaicMarks) : RawChartKey c :=
  rawChartKey R c (p.finite j z.1) (p.scale j) z.2

def completedRecordLaw (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) : Measure (ChartRecord c) :=
  ((completedReferenceLaw R c P).prod (Measure.pi fun _ => blockSeedsLaw)).map (recordOf c P r)

def actualRecordLaw {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ) (j : ℕ) : Measure (ChartRecord c) :=
  (finiteChartMeasure R p c bound j).map fun z => recordOf c (p.scale j) (F j c)
    (finiteKey R p c j z, fun b => actualBlockSeeds R c b (p.finite j z.1) (p.scale j) z.2)

def IsCompletionLimit {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders) (c : FiniteChartCode) (bound : ℕ) (L : BlockLimits Ω) (N : CompletionLimits c) : Prop :=
  IsProbabilityMeasure N.reference ∧
  S03.WeakLimit (fun j => completedRecordLaw R c (p.scale j) (F j c)) N.reference ∧
  S03.WeakLimit (actualRecordLaw R p F c bound) N.actual ∧
  N.actual.map (fun e => (e.1.1,e.2)) = (limitChartMeasure R p c bound).map
    (fun z => ((L.cut c z).1,fun b => L.actual c b z)) ∧
  (∀ᵐ e ∂N.reference, ∀ b, (e.2 b).1 = scaleParameter R c b e.1.1) ∧
  ∃ (hs : ∀ b, Measurable (scaleParameter R c b)) (hμ : ∀ b, IsFiniteMeasure (L.reference c b)),
    letI := hμ
    N.reference.map (fun e => (e.1,fun b => (e.2 b).2)) =
      (N.reference.map Prod.fst) ⊗ₘ
        (F08.priorKernel (L.reference c) (scaleParameter R c) hs).comap Prod.fst measurable_fst

def OnComparisons (S : ∀ {Ω : Type} [MeasurableSpace Ω], PrimaryData Ω → LocalReaders →
    (c : FiniteChartCode) → ℕ → CompletionLimits c → Prop) : Prop :=
  OnBlockCharts R fun p F L c => ∀ bound (N : CompletionLimits c),
    IsCompletionLimit R p F c bound L N → S p F c bound N

end CriticalFK.P1300.At
