import CriticalFK.P1621Assembly
import CriticalFK.P1374Main
import CriticalFK.P1377Data

/-! P1823: the limits of the parts of the pieces, as sets which are read from the marked sphere, the height, the tree and four data
(a `Shape`). The limit cells are not in the view, so a cell is replaced by the loops which are born in it: the loop around the disk at a
positive address is the loop one of whose sides has the area of the node.

* window: closure of all loops born below the jumps of a node in a set of times (sweeps and terminals);
* germ: intersection of the windows just before a time (active edge before a jump; a target edge);
* arc: closure of the germs at the targets with the labels n of a birth whose place on the boundary lies in an interval (rings). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1823
open I01 P701 P1621
open P560 (labelAt Present Inherits)
open P594 (perimOf nodeArea)

/-- Marked sphere, height and tree. -/
abbrev TreeView := MarkedTarget × S12.PrimaryInput

/-- Kind, address, two real numbers. Kind 0: empty; 1: window between two times; 2: everything after a time;
3: the point just before a time; 4: a part of a ring, given by the birth and an interval of places of labels. -/
abbrev Shape := ℕ × S12.Address × ℝ × ℝ

/-! Sets of the view. -/

/-- The disk at a is there and lies inside a loop. -/
def SignAt (t : S12.PrimaryInput) (a : S12.Address) : Prop := (t a).elim (fun _ => False) fun v => v.2.1 = true

/-- One side of the loop η has the area of the disk at the positive address a. -/
def Bounds (v : TreeView) (a : S12.Address) (η : ST3.Loop) : Prop :=
  SignAt v.2 a ∧ ∃ side : Bool,
    ENNReal.ofReal (Real.exp (2 * v.1.2.2)) * (v.1.1.1.2 : Measure ST3.Sphere) (S08.sideDomain η side) = nodeArea (v.2 a)

/-- The loops around the disk at a. -/
def born (v : TreeView) (a : S12.Address) : Set ST1.Sphere :=
  ⋃ i : ST3.Occurrence v.1.1.2, ⋃ (_ : Bounds v a (ST3.occurrenceLoop i)), (ST3.occurrenceLoop i).trace

/-- Jump of the total side length of the node a at the time σ. -/
def jumpAt (t : S12.PrimaryInput) (a : S12.Address) (σ : ℝ≥0) : ℝ :=
  (t a).elim (fun _ => 0) fun v => P1153.G (P1153.path v) σ

/-- The child number n of a is cut off at a time in I. -/
def CutIn (t : S12.PrimaryInput) (a : S12.Address) (n : ℕ) (I : Set ℝ) : Prop :=
  ∃ σ : ℝ≥0, (σ : ℝ) ∈ I ∧ jumpAt t a σ ≠ 0 ∧ |jumpAt t a σ| = perimOf (t (childAddress a n))

/-- All loops born at or below the children which a cuts off at a time in I. -/
def windowRaw (v : TreeView) (a : S12.Address) (I : Set ℝ) : Set ST1.Sphere :=
  ⋃ n : ℕ, ⋃ (_ : CutIn v.2 a n I), ⋃ b : S12.Address, born v (childAddress a n ++ b)

def window (v : TreeView) (a : S12.Address) (I : Set ℝ) : Set ST1.Sphere := closure (windowRaw v a I)

/-- What is left of the windows of a just before the time τ. -/
def germ (v : TreeView) (a : S12.Address) (τ : ℝ) : Set ST1.Sphere := ⋂ m : ℕ, window v a (Ioo (τ - 1 / ((m : ℝ) + 1)) τ)

/-- The label n of the birth b becomes the target of the disk at d: the list of b goes down to d and n is the first label there. -/
def IsRest (t : S12.PrimaryInput) (b : S12.Address) (n : ℕ) (d : S12.Address) : Prop :=
  b <+: d ∧ (∀ d', b <+: d' → d' <+: d → d' ≠ b → Inherits t d') ∧ Present t d n ∧ ∀ j < n, ¬ Present t d j

/-- Life time of the node a. -/
def lifeAt (t : S12.PrimaryInput) (a : S12.Address) : ℝ := (t a).elim (fun _ => 0) fun v => (P1153.life v).toReal

def arcRaw (v : TreeView) (b : S12.Address) (α β : ℝ) : Set ST1.Sphere :=
  ⋃ n : ℕ, ⋃ (_ : α < labelAt v.2 b n ∧ labelAt v.2 b n < β), ⋃ d : S12.Address, ⋃ (_ : IsRest v.2 b n d), germ v d (lifeAt v.2 d)

/-- The set which belongs to a shape. -/
def shapeSet (v : TreeView) (q : Shape) : Set ST1.Sphere :=
  if q.1 = 1 then window v q.2.1 (Ioo q.2.2.1 q.2.2.2) else
  if q.1 = 2 then window v q.2.1 (Ioi q.2.2.1) else
  if q.1 = 3 then germ v q.2.1 q.2.2.1 else
  if q.1 = 4 then closure (arcRaw v q.2.1 q.2.2.1 q.2.2.2) else ∅

/-! Which sequences of finite sets belong to a shape. -/
section Finite
variable {Ω : Type} [MeasurableSpace Ω]

/-- One set of flags of every finite map of the sequence. -/
abbrev Parts (p : PrimaryData Ω) (ω : Ω) := ∀ j, Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val)

/-- The step numbers f j have the limit time t. If t is a jump of the limit path, then f j is the step at the jump (`after = 0`) or the step
after it (`after = 1`). -/
def Stop (p : PrimaryData Ω) (ω : Ω) (a : S12.Address) (v : S12.PrimaryNode) (after : ℕ) (f : ℕ → ℕ) (t : ℝ≥0) : Prop :=
  Tendsto (fun j => (f j : ℝ) / F05.peelingTime (p.scale j)) atTop (𝓝 (t : ℝ)) ∧
    (P1153.G (P1153.path v) t ≠ 0 → ∃ I : ℕ → ℕ, P1374.At p ω a v I t ∧ ∀ᶠ j in atTop, f j = I j + after)

/-- The edge number n of the list of the caller at b; empty if there is no such caller. -/
def listEdge (x : PalmSample) (b : S12.Address) (n : ℕ) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ c, ⋃ (_ : finiteCaller x b = some c), P1377.targetEdge x.2.1 c n

def FollowsWindow (p : PrimaryData Ω) (ω : Ω) (A : Parts p ω) (a : S12.Address) (lo hi : ℝ) : Prop :=
  ∃ (v : S12.PrimaryNode) (f h : ℕ → ℕ) (s t : ℝ≥0), (p.limit ω).tree a = .inr v ∧ lo = s ∧ hi = t ∧ s < t ∧
    (t : ℝ) ≤ (P1153.life v).toReal ∧ Stop p ω a v 1 f s ∧ Stop p ω a v 0 h t ∧
    ∀ᶠ j in atTop, A j = exploredCell (p.finite j ω) a (f j) (h j)

def FollowsRest (p : PrimaryData Ω) (ω : Ω) (A : Parts p ω) (a : S12.Address) (lo : ℝ) : Prop :=
  ∃ (v : S12.PrimaryNode) (f : ℕ → ℕ) (s : ℝ≥0), (p.limit ω).tree a = .inr v ∧ lo = s ∧
    (s : ℝ) < (P1153.life v).toReal ∧ Stop p ω a v 1 f s ∧
    ∀ᶠ j in atTop, ∃ z, requestState (p.finite j ω) a (f j) = some z ∧ A j = z.disk.cell

def FollowsPoint (p : PrimaryData Ω) (ω : Ω) (A : Parts p ω) (a : S12.Address) (lo : ℝ) : Prop :=
  ∃ (v : S12.PrimaryNode) (I : ℕ → ℕ) (τ : ℝ≥0), (p.limit ω).tree a = .inr v ∧ lo = τ ∧
    (τ : ℝ) < (P1153.life v).toReal ∧ P1153.G (P1153.path v) τ ≠ 0 ∧ P1374.At p ω a v I τ ∧
    ∀ᶠ j in atTop, ∃ z, requestState (p.finite j ω) a (I j) = some z ∧ A j = activeEdgeTrace z

/-- The labels of b with places in the interval have their edges at A, and finitely many of these edges come near to every point of A. -/
def FollowsArc (p : PrimaryData Ω) (ω : Ω) (A : Parts p ω) (b : S12.Address) (α β : ℝ) : Prop :=
  (b = [] ∨ b = [0] ∨ SignAt (p.limit ω).tree b) ∧
  (∀ n, α < labelAt (p.limit ω).tree b n → labelAt (p.limit ω).tree b n < β →
    ∀ᶠ j in atTop, (listEdge (p.finite j ω) b n ∩ A j).Nonempty) ∧
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset ℕ, (∀ n ∈ F, α < labelAt (p.limit ω).tree b n ∧ labelAt (p.limit ω).tree b n < β) ∧
    ∀ᶠ j in atTop, ∀ z ∈ A j, ∃ n ∈ F, ∃ w ∈ listEdge (p.finite j ω) b n, dist (p.placement ω j z) (p.placement ω j w) < ε

/-- The sets A j belong to the shape q. -/
def Follows (p : PrimaryData Ω) (ω : Ω) (A : Parts p ω) (q : Shape) : Prop :=
  if q.1 = 1 then FollowsWindow p ω A q.2.1 q.2.2.1 q.2.2.2 else
  if q.1 = 2 then FollowsRest p ω A q.2.1 q.2.2.1 else
  if q.1 = 3 then FollowsPoint p ω A q.2.1 q.2.2.1 else
  if q.1 = 4 then FollowsArc p ω A q.2.1 q.2.2.1 q.2.2.2 else ∀ᶠ j in atTop, A j = ∅

/-- Every disk inside a loop (not a root) has a loop of the sphere around it, by the areas; every such loop comes near to the finite disks. -/
def LoopsFit (x : RawSurfaceData Ω) (ω : Ω) : Prop :=
  ∀ a, a ≠ [] → a ≠ [0] → SignAt (x.primary.limit ω).tree a →
    (∃ i : ST3.Occurrence (treeView x ω).1.1.2, Bounds (treeView x ω) a (ST3.occurrenceLoop i)) ∧
    ∀ z ∈ born (treeView x ω) a, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, ∃ c, finiteCaller (x.primary.finite j ω) a = some c ∧ ∃ q ∈ c.disk.cell, dist (gaugePlacement .marks x ω j q) z < ε

end Finite

/-- Different loops of a collection have different areas on every choice of sides, and loops have area zero. -/
def LoopsApart (w : ST2.State × ST3.LoopCollection) : Prop :=
  (∀ i i' : ST3.Occurrence w.2, ∀ s s' : Bool, (w.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop i) s) =
    (w.1.2 : Measure ST3.Sphere) (S08.sideDomain (ST3.occurrenceLoop i') s') → i = i') ∧
  ∀ i : ST3.Occurrence w.2, (w.1.2 : Measure ST3.Sphere) (ST3.occurrenceLoop i).trace = 0

/-! Requests of the pieces of a chart. -/

/-- A request which reads a ring. -/
def isRing : MosaicRequest → Bool
  | .face _ _ | .chunk _ _ _ _ | .central _ _ => true
  | _ => false

/-- The request of the piece k of the block b. -/
def pieceRequest (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) : Option MosaicRequest :=
  ((c.groups.getD b.val [])[k]?).bind fun i => (mosaicRequests c.key.requests)[i]?

/-- The part of the piece k of block b between the fractions s and t belongs to a shape. -/
def shapeReading (c : FiniteChartCode) (b : Fin c.blocks) (k : ℕ) (s t : ℚ) : Reading Shape c where
  measure x := allChartMeasure x.primary c
  holds x _ z q := Follows x.primary z.1 (fun j => refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (.inr (k,s,t))) q
  ac x := charts_ac x c

end CriticalFK.P1823
