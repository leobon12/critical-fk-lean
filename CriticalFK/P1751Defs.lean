import CriticalFK.P1751Repair
import CriticalFK.P1402Join
import CriticalFK.P1302Codes
import CriticalFK.P564FanBorel

/-! P1751: the objects of the peeling product. The mass of a whole chart is split into a part which the raw key
fixes (`keyPart`), a finite list of hidden data (`Hidden`: sides and places of the jumps, rejected targets) and
the nuisance data (`NPart`: decorations, runs, terminal disks which no block retains). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1751
open I01 P1299 P1402

abbrev requests (c : FiniteChartCode) : MosaicRequests := mosaicRequests c.key.requests
abbrev piecesOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : List (MosaicPiece x) :=
  finiteMosaicPieces x P c.key.requests m

/-- Every caller which the chart uses has a terminal, and the disk cut off by a designated jump is explored
or retained. The other charts leave out a disk without a triangle. -/
def Closed (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  (∀ a ∈ P1302.callers c, ∃ t, MosaicRequest.terminal a t ∈ requests c) ∧
  ∀ p ∈ piecesOf c P m x, p.request.isJump = true → p.first ∈ P1302.entered c x p.request.address

def Whole (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  (c.Realized x P m ∧ Balanced c P x m) ∧ Closed c P m x

/-- Number of entries of the target list of the birth b which the chart reads. -/
def poolLen (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : ℕ :=
  ((P1302.callers c).filterMap fun a =>
    if poolBirth x a = b ∧ P1302.readsTarget c a then (targetPoolIndex x a).map (· + 1) else none).foldr max 0

def rimLen (x : PalmSample) (a : S12.Address) : ℕ := ((mosaicCaller x a).map (·.originalRim.length)).getD 0

/-- The entries themselves, as slots of the rim of the birth; and the length of this rim. -/
def pool (c : FiniteChartCode) (x : PalmSample) (b : S12.Address) : Option (ℕ × List ℕ) :=
  if poolBirth x b = b then some (rimLen x b, (List.range (poolLen c x b)).map fun j =>
    ((mosaicCaller x b).bind fun d => (d.targetAt x.2.1 j).map fun t => d.originalRim.idxOf t).getD 0) else none

/-- Everything which a whole chart sees of the map. -/
abbrev FullCode := P1302.ChartOutcome × List (Option (ℕ × List ℕ))
def full (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : FullCode :=
  (P1302.chartCode c x P m, (P1302.callers c).map (pool c x))

/-- The whole charts with the same data. -/
def cls (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Set PalmSample :=
  {y | Whole c P m y ∧ full c P m y = full c P m x}

def Live (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Prop :=
  Whole c P m x ∧ pairLaw P (cls c P m x) ≠ 0

/-- Sides of the designated jumps, places of all pieces in their callers, target lists. -/
abbrev Hidden := List (List F14.Side × ℕ) × List (Option (ℕ × List ℕ))
def hidden (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : Hidden :=
  ((piecesOf c P m x).map fun p => (if p.request.isJump then p.events.map fun e => e.step.side else [], p.first),
    (P1302.callers c).map (pool c x))

/-- Entries of the list of a which are first coordinates of the chart. -/
def recorded (c : FiniteChartCode) (a : S12.Address) : ℕ :=
  (c.key.marks.filter fun q => q.1 = a ∧ 0 < q.2).length

/-- Each entry which no coordinate records is uniform on its rim. -/
def hiddenMass (c : FiniteChartCode) (h : Hidden) : ℝ≥0∞ :=
  (((P1302.callers c).zip h.2).map fun q =>
    (q.2.map fun v => ((v.1 : ℝ≥0∞)⁻¹) ^ (v.2.length - recorded c q.1)).getD 1).prod

/-- Exact weight of the data of a whole chart. -/
def fullMass (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : ℝ≥0∞ :=
  P1302.chartMass P (P1302.chartCode c x P m) * hiddenMass c (hidden c P m x)

/-- Decorations of nuisance sweeps, runs of nuisance chunks, terminal disks which no block retains. -/
abbrev NPart (c : FiniteChartCode) := (Fin c.key.schema.sweeps → List StepDecoration) ×
  (Fin c.key.schema.chunks → List ℕ) × (Fin (requests c).length → Option S08.Filling)

/-- Terminals which are not payload of a block. -/
def FreeTerminal (c : FiniteChartCode) (i : ℕ) : Prop :=
  retainedTerminal c.key.requests i = true ∧ ¬ ∃ b, i ∈ (compiledLayout c b).terminals

def terminalAt (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (i : ℕ) : Option S08.Filling :=
  ((piecesOf c P m x)[i]?).bind (·.terminalDisk)

def npart (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : NPart c :=
  (fun i => if c.sweepRetained i.val then [] else (actualSweep x P c.key.requests m i.val).map Prod.snd,
    fun j => if c.chunkRetained j then [] else actualChunkRuns x P c.key.requests m j.val,
    fun i => if FreeTerminal c i.val then terminalAt c P m x i.val else none)

/-- The chunk which contains the marked link: its first run is size-biased. -/
def IsHead (c : FiniteChartCode) (j : ℕ) : Prop :=
  ∃ i u, (requests c)[i]? = some (.central .start u) ∧ chunkRank (requests c) i = j

/-- n runs with sum s: total mass, and the law given n and s. -/
def runsMass (head : Prop) (n s : ℕ) : ℝ≥0∞ :=
  ((if head then (n + s).choose s else (n + s - 1).choose s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (n + s)
def runsLaw (head : Prop) (n s : ℕ) (l : List ℕ) : ℝ≥0∞ :=
  if l.length = n ∧ l.sum = s then
    (if head then (l.headD 0 : ℝ≥0∞) + 1 else 1) *
      ((if head then (n + s).choose s else (n + s - 1).choose s : ℕ) : ℝ≥0∞)⁻¹ else 0

def decorationLaw (w : List S08.RawMove) (l : List StepDecoration) : ℝ≥0∞ :=
  if l.length = w.length then ((w.zip l).map fun q => stepDecorationMass q.1 q.2).prod else 0

/-- Law of the nuisance data given the rest of the chart x. -/
def npMass (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (n : NPart c) : ℝ≥0∞ :=
  (∏ i, if c.sweepRetained i.val then (if n.1 i = [] then 1 else 0) else
    decorationLaw ((actualSweep x P c.key.requests m i.val).map Prod.fst) (n.1 i)) *
  (∏ j, if c.chunkRetained j then (if n.2.1 j = [] then 1 else 0) else
    runsLaw (IsHead c j.val) (actualChunkRuns x P c.key.requests m j.val).length
      (actualChunkRuns x P c.key.requests m j.val).sum (n.2.1 j)) *
  ∏ i, if FreeTerminal c i.val then
    ((n.2.2 i).map fun D => S13.terminalAtomMass ((terminalAt c P m x i.val).map Sigma.fst) D).getD 0
    else if n.2.2 i = none then 1 else 0

/-- Rings of the nuisance sweeps are balanced. -/
def Even (c : FiniteChartCode) (P : ℝ) (n : NPart c) : Prop :=
  ∀ i, ∀ d ∈ n.1 i, ∀ s runs, d.1 = F14.Step.face s runs → |(runs.sum : ℝ) - runs.length| ≤ P ^ (3/4 : ℝ)

/-- What one caller pays apart from its words and fillings: source, target, survival, designated jumps. -/
def frameMass (o : P1302.CallerCode) : ℝ≥0∞ :=
  (if o.source.isSome then (o.size : ℝ≥0∞)⁻¹ else 1) * ((o.target.map fun q => (q.1 : ℝ≥0∞)⁻¹).getD 1) *
    ENNReal.ofReal (S03.f o.rest.1 / S03.f o.size) *
    (o.steps.zipIdx.map fun q => if q.2 ∈ o.entered then
      ENNReal.ofReal (S03.cStar⁻¹ ^ 2 * S03.f q.1.1.child) else 1).prod

/-- The factor which key and hidden data fix. -/
def keyPart (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : ℝ≥0∞ :=
  ENNReal.ofReal (perimeterDensity P (palmBlue x)) *
    (if ∃ j, c.chunkRetained j ∧ IsHead c j.val then 2 * ENNReal.ofReal (keyBias c (rawChartKey c x P m)) else 1) *
    (∏ j, if c.chunkRetained j then 1 else runsMass (IsHead c j.val)
      (actualChunkRuns x P c.key.requests m j.val).length (actualChunkRuns x P c.key.requests m j.val).sum) *
    (((P1302.chartCode c x P m).2.map fun q => (q.map frameMass).getD 1).prod) *
    ((∏ b, P1300.blockWords ((rawChartKey c x P m).1 b)) * P1300.nuisanceWords (rawChartKey c x P m).2)

/-- Three perimeters of each caller: at the start, at its last seen step, and of the rim of its birth. -/
def callerSizes (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) : List ℕ :=
  (P1302.chartCode c x P m).2.flatMap fun q =>
    (q.map fun o => [o.size, o.rest.1, (o.target.map (·.1)).getD o.size]).getD [0, 0, 0]

/-- A statement on keys near each good point, on tubes, with any tolerance. -/
def AtKeys (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales)
    (Q : ℝ → ℕ → RawChartKey c → Prop) : Prop :=
  ∀ s ∈ U, ∀ K > 0, ∀ δ > 0, ∃ V, IsOpen V ∧ s ∈ V ∧ ∀ᶠ j in atTop, ∀ k, KeyFine c (P j) k ∧ ok j k →
    (keyPair c (P j) k).1 ∈ V → keyPair c (P j) k ∈ tube (chunkScale c) K → Q δ j k

/-- Perimeters of whole charts follow the scales. -/
def Sizes (c : FiniteChartCode) (P : ℕ → ℝ) (ok : ℕ → RawChartKey c → Prop) (U : Set ChartScales)
    (σ : ℕ → ChartScales → ℝ) : Prop :=
  (∀ i, ContinuousOn (σ i) U ∧ ∀ s ∈ U, 0 < σ i s) ∧
    AtKeys c P ok U fun δ j k => ∀ m x, Live c (P j) m x → rawChartKey c x (P j) m = k →
      ∀ (i n : ℕ), (callerSizes c (P j) m x)[i]? = some n → |(n : ℝ) / P j - σ i (keyPair c (P j) k).1| ≤ δ

/-- Order of the mass of a key at fixed marks. -/
def unitWeight (c : FiniteChartCode) (P : ℝ) (k : RawChartKey c) : ℝ := P1300.markUnit c P * weight c P k

/-- Hidden data which occur with the key k at the marks m. -/
def hiddenOf (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) : Set Hidden :=
  {h | ∃ x, Live c P m x ∧ rawChartKey c x P m = k ∧ hidden c P m x = h}
def hiddenSum (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (k : RawChartKey c) : ℝ≥0∞ :=
  ∑' h : hiddenOf c P m k, hiddenMass c h

end CriticalFK.P1751
