import CriticalFK.S19DefsSpine
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Card

/-! S19-owned deterministic witnesses. `X`, vertices, edge traces and the
physical disk are supplied by their owners; this does not define a second map
or sphere. Primitive records contain data only, never a conclusion to be proved. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Classical
namespace CriticalFK.S19

structure Exponents where
  tau : ℝ
  rho : ℝ
  s : ℝ
  sigma : ℝ
  delta : ℝ
  a : ℝ
  b : ℝ

def Exponents.Admissible (e : Exponents) (xi : ℝ) : Prop :=
  1 / 4 < e.tau ∧ e.tau < e.rho ∧ e.rho < e.s ∧ e.s < e.sigma ∧
  e.sigma < min xi 1 ∧ 0 < e.delta ∧
  e.delta < min (1 / 4) ((e.sigma - e.rho) / 8) ∧
  1 < e.a ∧ e.a < e.b ∧
  e.b - 1 < min (e.delta / 8) (min ((e.sigma - e.rho) / 8) ((e.s - e.rho) / 4))

/-- `red` is the colour of the boundary of the balanced disk which is tested. No reader of this file
uses it; the actual experiments hand it to the drawing (`I01.mainBad`), so that every statement for
all buffers speaks about both colours. -/
structure Buffers where
  cost : ℝ
  time : ℝ
  strip : ℝ
  red : Bool

def Buffers.Admissible (c : Buffers) : Prop := 1 ≤ c.cost ∧ 1 ≤ c.time ∧ 1 ≤ c.strip

def TestedRange (e : Exponents) (C P : ℝ) (p k N : ℕ) : Prop :=
  1 < P ∧ InPerimeterBand P k p ∧ (k : ℝ) ≤ C * N ∧
    (k + N : ℝ) ≤ (1 - e.delta) * Real.log P

def timeWidth (T x : ℝ) : ℝ := T * Real.exp (-x)
def gridSpacing (T b : ℝ) (N : ℕ) : ℕ := max 1 ⌊timeWidth T (b * N)⌋₊

/-- A countable candidate with an occurrence-level cap and designated side.
No simplicity, measurability or existence is built into the data. -/
structure SeparatorData (X V : Type) [TopologicalSpace X] where
  vertices : List V
  boundary : C(unitInterval, X)
  realTrace : Set X
  capTrace : Set X
  side : Set X
  capEnds : F14.Occurrence × F14.Occurrence
  circuit : Bool

/-- Geometry read from an actual embedded segment and its joined sphere. -/
structure SegmentGeometry (X V : Type) [TopologicalSpace X] where
  trajectory : C(ℝ, X)
  blue : ℝ → V
  lifetime : ℝ
  physical : Set X
  vertex : V → X
  adjacent : V → V → Prop
  edgeTrace : V → V → Set X
  distance : V → V → ℝ
  candidates : ℕ → SeparatorData X V

def realEdgeTrace {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (w : SeparatorData X V) : Set X :=
  ⋃ i : Fin (w.vertices.length - 1),
    ⋃ (u : V) (_ : w.vertices[i.val]? = some u),
    ⋃ (v : V) (_ : w.vertices[i.val + 1]? = some v), g.edgeTrace u v

def ValidSeparator {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (w : SeparatorData X V) : Prop :=
  2 ≤ w.vertices.length ∧ w.vertices.IsChain g.adjacent ∧
  (if w.circuit then w.vertices.dropLast.Nodup ∧ w.vertices.head? = w.vertices.getLast?
    else w.vertices.Nodup) ∧
  w.realTrace = realEdgeTrace g w ∧ w.realTrace ⊆ g.physical ∧
  w.boundary 0 = w.boundary 1 ∧
  Set.InjOn w.boundary {t | (t : ℝ) < 1} ∧
  Set.range w.boundary = w.realTrace ∪ w.capTrace ∧
  (w.capTrace \ w.realTrace) ∩ g.physical = ∅ ∧
  (if w.circuit then w.capTrace = ∅ else True) ∧
  IsOpen w.side ∧ IsConnected w.side ∧ frontier w.side = Set.range w.boundary

def separatorCost {X V : Type} [TopologicalSpace X] (w : SeparatorData X V) : ℝ :=
  (w.vertices.length - 1 : ℕ)

/-- The component containing the tested time, with real (never cap) hits. -/
def GoodWitness {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) (t : ℝ) (j : ℕ) : Prop :=
  let w := g.candidates j
  ValidSeparator g w ∧
  separatorCost w ≤ c.cost * scale * Real.exp (-e.s * (k + N)) ∧
  g.trajectory 0 ∉ closure w.side ∧ g.trajectory g.lifetime ∉ closure w.side ∧
  ∃ l r : ℝ, 0 ≤ l ∧ l < t ∧ t < r ∧ r ≤ g.lifetime ∧
    connectedComponentIn {u | u ∈ Icc 0 g.lifetime ∧ g.trajectory u ∈ w.side} t = Ioo l r ∧
    (gridSpacing T e.b N : ℝ) < t - l ∧ (gridSpacing T e.b N : ℝ) < r - t ∧
    t - l ≤ c.time * timeWidth T (e.a * N) ∧
    r - t ≤ c.time * timeWidth T (e.a * N) ∧
    g.trajectory l ∈ w.realTrace ∧ g.trajectory r ∈ w.realTrace

def GoodTime {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) (t : ℝ) : Prop :=
  ∃ j : ℕ, GoodWitness g e c scale T k N t j

def TestedTime {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (T : ℝ) (N t : ℕ) : Prop :=
  t % gridSpacing T e.b N = 0 ∧
  c.strip * timeWidth T (e.a * N) < t ∧
  (t : ℝ) < g.lifetime - c.strip * timeWidth T (e.a * N)

def badTimes {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) : Finset ℕ :=
  (Finset.range (⌊g.lifetime⌋₊ + 1)).filter fun t =>
    TestedTime g e c T N t ∧ ¬ GoodTime g e c scale T k N t

def badCount {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) (left width : ℝ) : ℕ :=
  ((badTimes g e c scale T k N).filter fun t : ℕ => left ≤ (t : ℝ) ∧ (t : ℝ) < left + width).card

def BadTimeSuccess {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) : Prop :=
  ∀ i : ℕ, (badCount g e c scale T k N (i * timeWidth T N) (timeWidth T N) : ℝ) ≤
    Real.exp (e.tau * (e.b - 1) * N)

/-- First-success selection is total; existence remains in `GoodTime`. -/
def firstWitness {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (e : Exponents) (c : Buffers)
    (scale T : ℝ) (k N : ℕ) (t : ℝ) : Option ℕ :=
  if h : GoodTime g e c scale T k N t then some (Nat.find h) else none

def joiningModulus {X V : Type} [TopologicalSpace X]
    (g : SegmentGeometry X V) (T : ℝ) (N : ℕ) : ℝ :=
  sSup {r | ∃ u ∈ Icc 0 g.lifetime, ∃ v ∈ Icc 0 g.lifetime,
    |u - v| ≤ timeWidth T N ∧ r = g.distance (g.blue u) (g.blue v)}

example (T b : ℝ) (N : ℕ) : 0 < gridSpacing T b N :=
  lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)

example {X V : Type} [TopologicalSpace X] (g : SegmentGeometry X V)
    (e : Exponents) (c : Buffers) (scale T : ℝ) (k N : ℕ) (t : ℝ)
    (h : ¬ GoodTime g e c scale T k N t) : firstWitness g e c scale T k N t = none := by
  simp [firstWitness, h]

end CriticalFK.S19
