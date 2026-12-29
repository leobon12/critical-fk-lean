import CriticalFK.I01DefsActualCharts
import CriticalFK.S13DefsComparison
import CriticalFK.S13DefsArea

/-! The completed reference measure R_P of Lemma 7.16 (pp. 123--124) and the
actual chart law A_P on the same countable raw key. The blocks are independent;
the nuisance chunks, sweeps and the remaining integers are then drawn with one
explicit positive mass on the EXACT completion fibre of (7.1). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- Raw words form a countable discrete space, like the lists of numbers in S08. -/
instance wordMeasurable : MeasurableSpace (List S08.RawMove) := ⊤
instance wordDiscrete : DiscreteMeasurableSpace (List S08.RawMove) := ⟨fun _ => trivial⟩

abbrev FiniteChartCode.firsts (c : FiniteChartCode) := c.key.schema.first.length

/-- Discrepancies of the nuisance chunks, all first-scale integers, and the raw
words of the nuisance sweeps. -/
abbrev NuisanceStage (c : FiniteChartCode) :=
  F07.IntVec c.key.schema.chunks × F07.IntVec c.firsts ×
    (Fin c.key.schema.sweeps → List S08.RawMove)

abbrev BlockAtoms (c : FiniteChartCode) := (b : Fin c.blocks) → BlockAtom c b

/-- The occurrence-labelled raw chart: everything the peeling weights see. -/
abbrev RawChartKey (c : FiniteChartCode) := BlockAtoms c × NuisanceStage c

def FiniteChartCode.chunkRetained (c : FiniteChartCode) (j : Fin c.key.schema.chunks) : Prop :=
  ∃ b, j ∈ (compiledLayout c b).chunks

def FiniteChartCode.sweepRetained (c : FiniteChartCode) (i : ℕ) : Prop :=
  ∃ b, i ∈ (compiledLayout c b).sweeps

/-- Discrepancies of all chunks: the retained ones are read from their block. -/
def keyDiscrepancy (c : FiniteChartCode) (k : RawChartKey c) : F07.IntVec c.key.schema.chunks :=
  fun j => k.2.1 j + ∑ b, localDiscrepancy (compiledLayout c b) (k.1 b).1.1 j

/-- Raw word of sweep number i, from its block or from the nuisance part. -/
def keyWord (c : FiniteChartCode) (k : RawChartKey c) (i : ℕ) : List S08.RawMove :=
  match (List.finRange c.blocks).findSome? (fun b =>
      if h : (compiledLayout c b).sweeps.idxOf i < (compiledLayout c b).sweeps.length then
        some (List.ofFn fun q => ((k.1 b).1.1.1.2 ⟨_,h⟩ q).1) else none) with
  | some w => w
  | none => if h : i < c.key.schema.sweeps then k.2.2.2 ⟨i,h⟩ else []

def firstValue (c : FiniteChartCode) (Y : F07.IntVec c.firsts) (q : S12.CoordinateKey) : ℤ :=
  if h : ∃ i : Fin c.firsts, c.key.schema.first[i] = q then Y h.choose else 0

def wordEndpoint (w : List S08.RawMove) : ℤ × ℤ :=
  ((w.map fun z => if z.1 = .left then z.2 else 0).sum,
    (w.map fun z => if z.1 = .right then z.2 else 0).sum)

/-- The completion fibre of (7.1): all block rows have their given values. -/
def completionFiber (c : FiniteChartCode) (a : BlockAtoms c)
    (e : F07.IntVec c.key.schema.chunks) : Set (F07.IntVec c.firsts) :=
  {Y | ∀ b, (compiledProgram c).eval Y
    (fun j => e j + ∑ b, localDiscrepancy (compiledLayout c b) (a b).1.1 j) b = (a b).1.2}

/-- Mass of the nuisance part given the blocks: Gaussian discrepancies at scale √P,
Gaussian integers at scale P on the fibre, durations at the peeling time, and iid
raw steps with the endpoint prescribed by the integers. Retained items are 0. -/
def nuisanceMass (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) (n : NuisanceStage c) : ℝ≥0∞ :=
  (∏ j, if c.chunkRetained j then (if n.1 j = 0 then 1 else 0) else
    ENNReal.ofReal (Real.exp (-(n.1 j : ℝ) ^ 2 / (2 * P)))) *
  S13.fiberMass (completionFiber c a n.1) P 1 0 n.2.1 *
  ∏ i, if c.sweepRetained i.val then (if n.2.2 i = [] then 1 else 0) else
    if wordEndpoint (n.2.2 i) = (firstValue c n.2.1 (.sweepLeft i), firstValue c n.2.1 (.sweepRight i))
    then S13.positiveCountMass (F05.peelingTime P) (n.2.2 i).length *
      ((n.2.2 i).map fun z => ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde z)).prod
    else 0

def nuisanceLaw (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) : Measure (NuisanceStage c) :=
  S13.normalizeOr (0,0,fun _ => []) (S13.atomicLaw (nuisanceMass c P a))

/-- R_P on raw keys. Its blocks are independent with their own reference laws. -/
def completedReferenceLaw (c : FiniteChartCode) (P : ℝ) : Measure (RawChartKey c) :=
  (Measure.pi fun b => referenceBlockLaw c b P) ⊗ₘ S13.kernelOrZero (nuisanceLaw c P)

/-- The raw key of one marked map. -/
def rawChartKey (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : RawChartKey c :=
  (fun b => actualBlockAtom c b x P m,
    fun j => if c.chunkRetained j then 0 else (chartCoordinates c.key x P m).e j,
    (chartCoordinates c.key x P m).Y,
    fun i => if c.sweepRetained i.val then [] else
      (actualSweep x P c.key.requests m i.val).map Prod.fst)

/-- S_P, computed from the raw key. -/
def keyScales (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ChartScales :=
  (fun i => if h : i < c.firsts then (k.2.2.1 ⟨i,h⟩ : ℝ) / P else 0,
    fun i => if i < c.key.schema.sweeps then ((keyWord c k i).length : ℝ) / F05.peelingTime P else 0,
    fun i => stepWordPath P (keyWord c k i))

/-- Z_P = e_o/√P for the nuisance chunks. -/
def keyNuisance (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℕ → ℝ := fun j =>
  if h : j < c.key.schema.chunks then (k.2.1 ⟨j,h⟩ : ℝ) / Real.sqrt P else 0

/-- (S,Z) and all payloads with their parameters: the arrays of p. 124. -/
abbrev ChartRecord (c : FiniteChartCode) :=
  (ChartScales × (ℕ → ℝ)) × (Fin c.blocks → BlockParameter × BlockPayload)

instance chartRecordTopology (c : FiniteChartCode) : TopologicalSpace (ChartRecord c) :=
  @instTopologicalSpaceProd _ _ inferInstance (@Pi.topologicalSpace _ _ fun _ =>
    @instTopologicalSpaceProd _ _ inferInstance inferInstance)
instance chartRecordMeasurable (c : FiniteChartCode) : MeasurableSpace (ChartRecord c) :=
  @Prod.instMeasurableSpace _ _ inferInstance (@MeasurableSpace.pi _ _ fun _ =>
    @Prod.instMeasurableSpace _ _ inferInstance inferInstance)

def recordOf (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (z : RawChartKey c × (Fin c.blocks → BlockSeeds)) : ChartRecord c :=
  ((keyScales c P z.1,keyNuisance c P z.1),
    fun b => (blockParameter (z.1.1 b) P,blockPayload (z.1.1 b) (z.2 b) P (r b)))

def completedRecordLaw (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) : Measure (ChartRecord c) :=
  ((completedReferenceLaw c P).prod (Measure.pi fun _ => blockSeedsLaw)).map (recordOf c P r)

section Actual
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders)
  (c : FiniteChartCode) (bound : ℕ)

def finiteKey (j : ℕ) (z : Ω × MosaicMarks) : RawChartKey c :=
  rawChartKey c (p.finite j z.1) (p.scale j) z.2

/-- A_P, with all augmented observations and the private tapes of the disks. -/
def actualRecordLaw (j : ℕ) : Measure (ChartRecord c) :=
  (finiteChartMeasure p c bound j).map fun z => recordOf c (p.scale j) (F j c)
    (finiteKey p c j z, fun b => actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2)

/-- Exact ledger on raw keys. A key which no chart of type c realizes has weight 0;
the whole likelihood quotient is kept in one factor. -/
def chartLedger (j : ℕ) : S13.DensityLedger (RawChartKey c) where
  actualMass k := finiteChartMeasure p c bound j {z | finiteKey p c j z = k}
  referenceMass k := completedReferenceLaw c (p.scale j) {k}
  factor f k := if f = .overallNormalization then
    finiteChartMeasure p c bound j {z | finiteKey p c j z = k} /
      completedReferenceLaw c (p.scale j) {k} else 1
  allowed _ k := ∃ x m, c.Realized x (p.scale j) m ∧ rawChartKey c x (p.scale j) m = k

/-- The two limits of p. 124, R and A = w R. Data only; see `IsCompletionLimit`. -/
structure CompletionLimits (c : FiniteChartCode) where
  reference : Measure (ChartRecord c)
  actual : Measure (ChartRecord c)

/-- The limits, and what the limiting reference looks like: S_b is read from S, and
the blocks are independent of the completion given S, with their own laws. -/
def IsCompletionLimit (L : BlockLimits Ω) (N : CompletionLimits c) : Prop :=
  IsProbabilityMeasure N.reference ∧
  S03.WeakLimit (fun j => completedRecordLaw c (p.scale j) (F j c)) N.reference ∧
  S03.WeakLimit (actualRecordLaw p F c bound) N.actual ∧
  N.actual.map (fun e => (e.1.1,e.2)) = (limitChartMeasure p c bound).map
    (fun z => ((L.cut c z).1,fun b => L.actual c b z)) ∧
  (∀ᵐ e ∂N.reference, ∀ b, (e.2 b).1 = scaleParameter c b e.1.1) ∧
  ∃ (hs : ∀ b, Measurable (scaleParameter c b)) (hμ : ∀ b, IsFiniteMeasure (L.reference c b)),
    letI := hμ
    N.reference.map (fun e => (e.1,fun b => (e.2 b).2)) =
      (N.reference.map Prod.fst) ⊗ₘ
        (F08.priorKernel (L.reference c) (scaleParameter c) hs).comap Prod.fst measurable_fst

/-- The likelihood quotient at stage j and in the limit. In the limit it reads only
the scales and the nuisance discrepancies. -/
def stageDensity (j : ℕ) : ChartRecord c → ℝ≥0∞ :=
  (actualRecordLaw p F c bound j).rnDeriv (completedRecordLaw c (p.scale j) (F j c))

def limitDensity {c : FiniteChartCode} (N : CompletionLimits c) : ChartScales × (ℕ → ℝ) → ℝ≥0∞ :=
  (N.actual.map Prod.fst).rnDeriv (N.reference.map Prod.fst)

/-- Lemma 7.16 as one explicit record. The localization number m keeps the mass where
the density is at most m+1 and damps the rest: cutoff min(1,(m+1)/w), localized
density min(w,m+1). No tube has to be chosen, and the tubes of the paper prove the
convergence and the uniform tail. -/
def chartComparison (N : CompletionLimits c) :
    S13.DensityComparison (ChartRecord c) ChartScales (ℕ → ℝ) where
  reference j := completedRecordLaw c (p.scale j) (F j c)
  actual := actualRecordLaw p F c bound
  referenceLimit := N.reference
  actualLimit := N.actual
  scales e := e.1.1
  discrepancy e := e.1.2
  cutoff m j e := min 1 ((m + 1) / stageDensity p F c bound j e)
  limitCutoff m e := min 1 ((m + 1) / limitDensity N e.1)
  weight m j e := (min (stageDensity p F c bound j e) (m + 1)).toReal
  limitWeight m s := (min (limitDensity N s) (m + 1)).toReal

/-- Entry modes of all pieces and the nuisance trees: the outside data without S. -/
abbrev OutsideRest := (ℕ → ℕ → EntryMode) × (ℕ → EntryMode) × TreeArray

instance outsideRestTopology : TopologicalSpace OutsideRest :=
  @instTopologicalSpaceProd _ _ inferInstance
    (@instTopologicalSpaceProd _ _ inferInstance inferInstance)

def finiteRest (j : ℕ) (z : Ω × MosaicMarks) : OutsideRest :=
  (outsideOf c (finiteChartCut c (p.finite j z.1) (p.scale j) z.2)).2

/-- Conditional law of the rest at size j given one raw key. -/
def finiteRestLaw (j : ℕ) (k : RawChartKey c) : Measure OutsideRest :=
  ((finiteChartMeasure p c bound j)[|{z | finiteKey p c j z = k}]).map (finiteRest p c j)

end Actual

theorem weight_le (p : PrimaryData Unit) (F : LocalReaders) (c : FiniteChartCode)
    (bound : ℕ) (N : CompletionLimits c) (m j : ℕ) (e : ChartRecord c) :
    (chartComparison p F c bound N).weight m j e ≤ m + 1 := by
  have h : min (stageDensity p F c bound j e) ((m : ℝ≥0∞) + 1) ≤ (m : ℝ≥0∞) + 1 := min_le_right _ _
  have h' := ENNReal.toReal_mono (by finiteness) h
  simpa [chartComparison, ENNReal.toReal_add] using h'

end CriticalFK.I01
