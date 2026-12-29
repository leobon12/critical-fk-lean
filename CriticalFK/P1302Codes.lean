import CriticalFK.P1302Main
import CriticalFK.S48DefsFan

/-! P1302: the full countable code of a chart: the runs of the central ring and, for every caller
which the chart uses, its explored steps with all fillings; and the product weight of a code. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1302
open I01

/-- What the chart sees of one caller. `source`: its slot, if recorded. `target`: length of the rim of
its birth, number of the entry in the private list, slot on that rim, if recorded. `steps`: explored
steps with the detached fillings. `rest`: the survivor, rooted at its active slot as in `terminalDisk`.
`entered`: numbers of the steps whose detached disk is itself explored; its filling is not repeated. -/
structure CallerCode where
  size : ℕ
  source : Option ℕ
  target : Option (ℕ × ℕ × ℕ)
  steps : List (F14.Step × S08.Filling)
  rest : S08.Filling
  entered : List ℕ
  deriving Countable

/-- Number of the first eligible entry, as in `targetPoolIndex`. -/
def targetIndex {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) : Option ℕ :=
  if h : ∃ j, ∃ t, d.targetAt x j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active then some (Nat.find h) else none

/-- The first L steps of a caller. -/
def codeOf {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) (L : ℕ)
    (entered : List ℕ) (src tgt : Bool) : CallerCode :=
  let tr := (callerTrace x d).take L
  { size := d.disk.filling.1
    source := if src = true ∧ d.fresh = true then some d.sourceIndex else none
    target := if tgt = true then (targetIndex x d).map fun j =>
      (d.originalRim.length, j, ((d.targetAt x j).map d.originalRim.idxOf).getD 0) else none
    steps := tr.zipIdx.map fun q =>
      (q.1.step, if q.2 ∈ entered then ⟨0,S03.pointDisk⟩ else q.1.child.filling)
    rest := (tr.getLast?.map (·.after.pointedDisk.filling)).getD d.disk.filling
    entered := entered }

/-- Weight of one caller: the source is uniform, so is each entry of the list on the rim of its birth,
the steps have the weights (5.1), then the ratio of the two partition functions, and the fillings are
critical disks. -/
def callerMass (o : CallerCode) : ℝ≥0∞ :=
  (if o.source.isSome then (o.size : ℝ≥0∞)⁻¹ else 1) *
    ((o.target.map fun q => (q.1 : ℝ≥0∞)⁻¹).getD 1) *
    ENNReal.ofReal (S03.f o.rest.1 / S03.f o.size) *
    (o.steps.zipIdx.map fun q => ENNReal.ofReal (S08.markedWeight q.1.1) *
      if q.2 ∈ o.entered then 1 else S13.terminalAtomMass (some q.1.1.child) q.1.2).prod *
    S13.terminalAtomMass (some o.rest.1) o.rest

/-- Descent by the numbers of the steps. -/
def stepCaller {k : ℕ} (x : FiniteSample k) : FanCaller (ST1.representative x.1.1) → List ℕ →
    Option (FanCaller (ST1.representative x.1.1))
  | d, [] => some d
  | d, i :: a => ((callerTrace x d)[i]?).bind fun e => stepCaller x (detachedCaller x d e) a

/-- The addresses above a in its fan, a included; the red root is `[0]`. -/
def ancestors (a : S12.Address) : List S12.Address :=
  a.inits.filter fun b => b ≠ [] ∨ a.head? ≠ some 0

/-- All callers which the chart uses. -/
def callers (c : FiniteChartCode) : List S12.Address :=
  ((mosaicRequests c.key.requests).flatMap fun q => ancestors q.address).dedup

/-- The step at which the child b (not a root) leaves its parent. -/
def childStep (x : PalmSample) (b : S12.Address) : Option ℕ := do
  let a := b.dropLast
  let i ← b.getLast?
  let (face, cutoff, rank) ← Encodable.decode (α := Bool × ℚ × ℕ) (if a = [] then i - 1 else i)
  if cutoff ≤ 0 then none else (mosaicJumpIndices x a (palmBlue x) cutoff face)[rank]?

/-- Steps of the caller a whose detached disk is explored further by the chart. -/
def entered (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) : List ℕ :=
  (callers c).filterMap fun b =>
    if b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a then childStep x b else none

/-- Number of steps of the caller a which the chart sees. -/
def stopStep (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (a : S12.Address) : ℕ :=
  (((finiteMosaicPieces x P c.key.requests m).filter fun p : MosaicPiece x =>
      p.request.address = a).map (fun p : MosaicPiece x => p.last) ++
    (entered c x a).map (· + 1)).foldr max 0

/-- The runs of the central ring; red bases before the first blue one count to the first run. -/
def centralRuns (x : PalmSample) : List ℕ :=
  (List.range (palmBlue x)).map fun k =>
    ((List.finRange (centralPanel x).length).filter fun i => (centralPanel x).baseIndex i = k).length - 1

abbrev ChartOutcome := List ℕ × List (Option CallerCode)

/-- The target of the caller a is a first coordinate of the chart (`chartMarkKeys`). -/
def readsTarget (c : FiniteChartCode) (a : S12.Address) : Prop :=
  ∃ q ∈ mosaicRequests c.key.requests, q.address = a ∧ q ≠ .terminal a .start ∧
    ∀ t u, q ≠ .central t u

def chartCode (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : ChartOutcome :=
  (centralRuns x, (callers c).map fun a => (mosaicCaller x a).map fun d =>
    codeOf x.2.1 d (stopStep c x P m a) (entered c x a)
      (decide ((a,0) ∈ c.key.marks)) (decide (readsTarget c a)))

/-- Weight of the central ring: the first run may be cut at each of its places. -/
def ringMass (P : ℝ) (runs : List ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (perimeterDensity P runs.length) * ((runs.headD 0 : ℕ) + 1 : ℝ≥0∞) *
    (runs.map S13.geometricRunMass).prod

def chartMass (P : ℝ) (o : ChartOutcome) : ℝ≥0∞ :=
  ringMass P o.1 * (o.2.map fun q => (q.map callerMass).getD 1).prod

def totalSteps (o : ChartOutcome) : ℕ := (o.2.map fun q => (q.map fun d => d.steps.length).getD 0).sum

/-- Steps which the key records. -/
def keySteps (c : FiniteChartCode) (k : RawChartKey c) : ℕ :=
  ∑ i : Fin c.key.schema.sweeps, (keyWord c k i.val).length

/-- Nothing is forgotten: a step which belongs to no piece and is not entered cuts off a disk without a
triangle; the rings are covered by their slices; a terminal is the last piece of its caller; no sweep
contains an entered step. -/
def Filled (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop :=
  let ps := finiteMosaicPieces x P c.key.requests m
  (∀ a ∈ callers c, ∀ i e, (mosaicTrace x a)[i]? = some e → i < stopStep c x P m a →
    (∀ p ∈ ps, p.request.address = a → p.request.isSweep = true ∨ p.request.isJump = true →
      ¬ (p.first ≤ i ∧ i < p.last)) → i ∉ entered c x a →
    (∃ s j, e.step = .bridge s j) ∧ S03.diskVolume e.child.filling.2 = 0) ∧
  (∀ i < palmBlue x, ∃ p ∈ ps, (∃ t u, p.request = .central t u) ∧ p.outerStart ≤ i ∧ i < p.outerStop) ∧
  (∀ p ∈ ps, p.request.isJump = true → ∀ e ∈ p.events, ∀ s runs, e.step = .face s runs →
    ∀ i < runs.length, ∃ q ∈ ps, q.request.address = p.request.address ∧ q.request.isJump = true ∧
      q.first = p.first ∧ q.outerStart ≤ i ∧ i < q.outerStop) ∧
  (∀ p ∈ ps, ∀ a t, p.request = .terminal a t → stopStep c x P m a = p.first) ∧
  ∀ a ∈ callers c, ∀ i ∈ entered c x a, ∀ p ∈ ps, p.request.address = a → p.request.isSweep = true →
    ¬ (p.first ≤ i ∧ i < p.last)

/-- A good chart at the marks m with key k and places s. -/
def Fits (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c) (s : List (ℕ × ℕ))
    (x : PalmSample) : Prop :=
  c.Realized x P m ∧ Proper c x P m ∧ InBounds c K P x m ∧ rawChartKey c x P m = k ∧
    places c x P m = s ∧ Filled c x P m

/-- The part of `Shadow` with a given code. -/
def ShadowAt (c : FiniteChartCode) (K P : ℝ) (m : MosaicMarks) (k : RawChartKey c)
    (l : P1118.DiskLists c) (s : List (ℕ × ℕ)) (o : ChartOutcome) : Set PalmSample :=
  {x | ∃ u : Seeds, Hits c K P m k l s (setTape x u) ∧ chartCode c (setTape x u) P m = o ∧
    ∀ q ∉ range (P1118.listIndex c l), u q = P562.palmTape x q}

end CriticalFK.P1302
