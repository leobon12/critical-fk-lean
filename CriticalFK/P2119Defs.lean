import CriticalFK.P1191Plan
import CriticalFK.P1920Plan
import CriticalFK.P1926Mostly

/-! P2119: the unexplored fillings at one raw key. What a chart sees of the map with N entries of every list (`full`), the place of a nuisance
entry in this code (`site`), the code with another filling at this place (`put`), and its exact weight (`massD`).
No clause of `H22.Balanced` which reads the map occurs: `Shut` is syntax of the requests. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 P564
open P1302 (callers CallerCode)
open P1596 (noCode)

/-- Syntax: every caller which the chart uses has a terminal, the red root is used, a mark which begins a piece ends another one. For
other codes the chart measure vanishes in the limit (`P2119.shut_limit`). -/
def Shut (c : FiniteChartCode) : Prop :=
  P1300.Linked (mosaicRequests c.key.requests) ∧ (∀ a ∈ callers c, ∃ t, MosaicRequest.terminal a t ∈ mosaicRequests c.key.requests) ∧ [0] ∈ callers c

/-- The samples which carry the whole mass. -/
def Typical (c : FiniteChartCode) (x : PalmSample) : Prop :=
  x.2.2.2 = false ∧ P1920.Aimed c x ∧ (∀ q, 0 < x.2.1.2 q ∧ x.2.1.2 q < 1) ∧ 0 < palmBlue x ∧ S03.centralWindow (palmBlue x) (palmRed x)

variable (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (N : ℕ) (x : PalmSample)

/-- Number of entries of the list of the birth a which are looked at: at least N if the source of a is recorded. (A birth without recorded
source is kept whole and is no birth of another caller; no header reads its list.) -/
def seen (a : S12.Address) : ℕ := max (H22.poolLen c x a) (if (a,0) ∈ c.key.marks then N else 0)

/-- `H22.pool` with these entries. -/
def pool (b : S12.Address) : Option (ℕ × List ℕ) :=
  if poolBirth x b = b then some (P1751.rimLen x b, (List.range (seen c N x b)).map fun j =>
    ((mosaicCaller x b).bind fun d => (d.targetAt x.2.1 j).map fun t => d.originalRim.idxOf t).getD 0) else none

/-- Codes of all callers with all fillings, lists, direction of the marked loop. -/
abbrev Data := (P1302.ChartOutcome × List (Option (ℕ × List ℕ))) × Bool

def full : Data := ((P1302.chartCode c x P m, (callers c).map (pool c N x)), physicalDirection x.2.1 x.2.2)

/-- A place in the code: the disk cut off by step t of the caller a, or (`none`) its rest. -/
abbrev Site := S12.Address × Option ℕ

def setDisk (G : S08.Filling) (t : Option ℕ) (o : CallerCode) : CallerCode := match t with
  | none => { o with rest := G }
  | some t => { o with steps := o.steps.modify t fun e => (e.1, G) }

def getDisk (t : Option ℕ) (o : CallerCode) : Option S08.Filling := match t with
  | none => some o.rest
  | some t => if t ∈ o.entered then none else (o.steps[t]?).map Prod.snd

/-- The code of the caller a in the data D. -/
def nodeOf (D : Data) (a : S12.Address) : Option CallerCode := (D.1.1.2[(callers c).idxOf a]?).join
def listOf (D : Data) (a : S12.Address) : Option (ℕ × List ℕ) := (D.1.2[(callers c).idxOf a]?).join

def got (s : Site) (D : Data) : Option S08.Filling := (nodeOf c D s.1).bind (getDisk s.2)
/-- The data with the filling G at the place s. -/
def put (s : Site) (G : S08.Filling) (D : Data) : Data :=
  (((D.1.1.1, D.1.1.2.modify ((callers c).idxOf s.1) (Option.map (setDisk G s.2))), D.1.2), D.2)

/-- Exact weight of the data (without the normalizer `P1920.zed`). -/
def massD (D : Data) : ℝ≥0∞ :=
  P1302.ringMass P D.1.1.1 * (∏ a ∈ (callers c).toFinset, P1920.nodeMass (P1920.srcOf c a) (listOf c D a).isSome
    ((nodeOf c D a).getD noCode) (((listOf c D a).map Prod.snd).getD [])) * 2⁻¹

/-- The place of nuisance entry number i. -/
def site (i : ℕ) : Option Site :=
  if ∃ g ∈ c.groups, i.unpair.1 ∈ g then none else
    ((finiteMosaicPieces x P c.key.requests m)[i.unpair.1]?).bind fun p => match p.request with
      | .terminal a _ => if i.unpair.2 = 0 then some (a, none) else none
      | .sweep a _ _ => (((List.range p.events.length).mergeSort fun s t =>
          ((p.events[s]?).map (·.child.filling.1)).getD 0 ≥ ((p.events[t]?).map (·.child.filling.1)).getD 0)[i.unpair.2]?).map
            fun s => (a, some (p.first + s))
      | _ => none

/-- Entry data and filling of the entries, as functions of the marked map. -/
def header : Header :=
  let rest := (outsideOf c (finiteChartCut c x P m)).2
  ((rest.1, rest.2.1), fun i => (nuisanceEntry c x P m i).map (·.disk.filling.1))

def fill (i : ℕ) : S08.Filling := ((nuisanceEntry c x P m i).map (·.disk.filling)).getD ⟨0, S03.pointDisk⟩

/-- A mode with the first N labels only. -/
def cutMode (e : EntryMode) : EntryMode :=
  (e.1, e.2.1, (fun j => if j < N then e.2.2.1 j else .inl ()), fun j => if j.unpair.1 < N ∧ j.unpair.2 < N then e.2.2.2 j else .inl ())
def cutHeader (h : Header) : Header := ((fun b i => cutMode N (h.1.1 b i), fun i => cutMode N (h.1.2 i)), h.2)

/-- The realized charts with the data of x. -/
def cell : Set PalmSample := {y | c.Realized y P m ∧ full c P m N y = full c P m N x}

/-! The three statements about maps. -/

/-- The exact mass of the realized charts with given data. -/
def CellLaw : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x, c.Realized x P m → Typical c x →
  NullMeasurableSet (cell c P m N x) (pairLaw P) ∧
    pairLaw P (cell c P m N x) = ENNReal.ofReal (P1920.zed P) * massD c P (full c P m N x)

/-- Key, header (with N labels), places and fillings of the entries are read off the data. -/
def ReadSame : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x y, c.Realized x P m → Typical c x →
  c.Realized y P m → Typical c y → full c P m N y = full c P m N x →
    rawChartKey c y P m = rawChartKey c x P m ∧ cutHeader N (header c P m y) = cutHeader N (header c P m x) ∧
      site c P m y = site c P m x ∧ fill c P m y = fill c P m x

/-- One unexplored filling may be exchanged for any other of the same perimeter; nothing else changes. -/
def Surgery : Prop := ∀ c : FiniteChartCode, c.Separable → Shut c → ∀ P : ℝ, 1 < P → ∀ m N x, c.Realized x P m → Typical c x →
  ∀ i n, (header c P m x).2 i = some n → ∃ s, site c P m x i = some s ∧ got c s (full c P m N x) = some (fill c P m x i) ∧
    ∀ G : S08.Filling, G.1 = n → ∃ y, c.Realized y P m ∧ Typical c y ∧ full c P m N y = put c s G (full c P m N x) ∧
      rawChartKey c y P m = rawChartKey c x P m ∧ cutHeader N (header c P m y) = cutHeader N (header c P m x) ∧
        site c P m y i = some s ∧ ∀ i', fill c P m y i' = if i' = i then G else fill c P m x i'

end CriticalFK.P2119
