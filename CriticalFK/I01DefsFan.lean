import CriticalFK.I01DefsPeeling
import CriticalFK.I01DefsPrototype
import CriticalFK.S12DefsCylinders

/-! Finite all-slot encoding. A continuation retains its original target rim
and pool; a complete birth gets its own pool. All queries use the same map,
physical signs and birth sources. Terminal survivors remain in the encoding. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- Least flag at the vertex of a point disk; it does not depend on the choice
of the anchor among the flags at this vertex. -/
def EmbeddedDisk.pointNumber {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : ℕ :=
  sInf {i | ∃ t : ST1.Flag n, flagNumber t = i ∧
    ST1.flagInclusion M.1.val t (ST1.triangleCorner (if D.blue then 0 else 2)) = D.point}

/-- A physical cell key, independent of the order in which it was reached.
The boundary occurrences, color and point anchor distinguish empty interiors. -/
def EmbeddedDisk.key {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) : List ℕ :=
  (if D.blue then 1 else 0) :: (if D.filling.1 = 0 then D.pointNumber else 0) ::
    (D.boundary.mergeSort (· ≤ ·))

structure FanCaller {n : ℕ+} (M : ST1.Decorated n) where
  disk : EmbeddedDisk M
  poolKey : List ℕ
  originalRim : List ℕ
  eligible : List ℕ
  sourceIndex : ℕ
  fresh : Bool
  positive : Bool

def freshCaller {k : ℕ} (x : FiniteSample k)
    (D : EmbeddedDisk (ST1.representative x.1.1)) (positive : Bool) :
    FanCaller (ST1.representative x.1.1) where
  disk := D
  poolKey := D.key
  originalRim := D.boundary.rotate
    (((cyclicSlot D.filling.1 (sourceSeed x.2 D.key)).map Fin.val).getD 0)
  eligible := D.boundary
  sourceIndex := ((cyclicSlot D.filling.1 (sourceSeed x.2 D.key)).map Fin.val).getD 0
  fresh := true
  positive := positive

def FanCaller.active {n : ℕ+} {M : ST1.Decorated n} (c : FanCaller M) : ℕ :=
  c.disk.boundary[c.sourceIndex]?.getD 0

def FanCaller.targetAt {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (j : ℕ) : Option ℕ := do
  let i ← cyclicSlot c.originalRim.length (targetSeed x.2 c.poolKey j)
  c.originalRim[i.val]?

/-- First eligible entry of the inherited private dense list. There is no
fresh sampling at a target switch. Existence is a finite-law obligation. -/
def FanCaller.target {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : Option ℕ :=
  if h : ∃ j, ∃ t, c.targetAt x j = some t ∧ t ∈ c.eligible ∧ t ≠ c.active
  then c.targetAt x (Nat.find h) else none

def callerTrace {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) :=
  match c.target x with
  | none => []
  | some t => routeTrace x c.disk c.sourceIndex (c.disk.boundary.idxOf t)

/-- Negative descendants retain the old rim labels. The active pinch is the
root occurrence of a detached bridge disk. Freshness is decided by the actual
remaining occurrence list, before any new source is read. -/
def detachedCaller {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) : FanCaller (ST1.representative x.1.1) :=
  match a.step with
  | .face _ _ => freshCaller x a.child true
  | .bridge _ _ =>
    let eligible := c.eligible.filter (· ∈ a.child.boundary)
    if eligible = [] then freshCaller x a.child false else
      ⟨a.child, c.poolKey, c.originalRim, eligible, 0, false, false⟩

/-- Stopping a single route does not discard its survivor. That target is
removed from its private list, and other eligible boundary targets continue. -/
def terminalCaller {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : Option (FanCaller (ST1.representative x.1.1)) := do
  let t ← c.target x
  let last := (callerTrace x c).getLast?
  let D := (last.map (·.after.disk)).getD c.disk
  let active := (last.map (·.after.frame.active)).getD c.active
  let eligible := c.eligible.filter (fun u => u ≠ t ∧ u ∈ D.boundary)
  if eligible = [] then none else
    some ⟨D, c.poolKey, c.originalRim, eligible, D.boundary.idxOf active, false, false⟩

def callerChildren {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : List (FanCaller (ST1.representative x.1.1)) :=
  (((callerTrace x c).map (detachedCaller x c)) ++ (terminalCaller x c).toList).mergeSort
    (fun a b => a.disk.filling.1 ≥ b.disk.filling.1)

/-- Address lookup is structural recursion on the finite address. It does
not assume termination or a mesh estimate for the whole tree. -/
def descendCaller {k : ℕ} (x : FiniteSample k) :
    FanCaller (ST1.representative x.1.1) → List ℕ → Option (FanCaller (ST1.representative x.1.1))
  | c, [] => some c
  | c, i :: a => ((callerChildren x c)[i]?).bind (fun d => descendCaller x d a)

/-- The initial blue caller is the root; address [0] begins the red caller.
All other child labels are shifted by one, so that the central pair is kept. -/
def finiteCaller (x : PalmSample) (a : S12.Address) :
    Option (FanCaller (ST1.representative x.2.1.1.1)) := do
  let pair ← embeddedCut (markedLoop x)
  match a with
  | [] => some (freshCaller x.2.1 pair.1 true)
  | 0 :: tail => descendCaller x.2.1 (freshCaller x.2.1 pair.2 true) tail
  | (i+1) :: tail => descendCaller x.2.1 (freshCaller x.2.1 pair.1 true) (i :: tail)

/-- Direction of the loop around a positive disk. A negative disk is not
surrounded by one loop; its coordinate is a constant. -/
def callerDirection {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : Bool :=
  c.positive && physicalDirection x c.disk.outerFlag

def callerPath {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (P : ℝ) : S12.SidePath :=
  let initial := frameAt c.disk.boundary c.sourceIndex
    (c.disk.boundary.idxOf ((c.target x).getD c.active))
  let lengths := initial.lengths :: (callerTrace x c).map (·.after.frame.lengths)
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun j =>
    let q := lengths[min j (lengths.length-1)]?.getD initial.lengths
    WithLp.toLp 2 ![(q.left : ℝ) / P, (q.right : ℝ) / P]

def callerNode {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) (birth : ℕ) (P unit : ℝ) : S12.PrimaryNode :=
  (birth, c.positive, callerDirection x c,
    (if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed x.2 c.disk.key else 0),
    ENNReal.ofReal ((callerTrace x c).length / F05.peelingTime P),
    ENNReal.ofReal (unit * (S03.diskVolume c.disk.filling.2 : ℝ)), callerPath x c P,
    (fun j => match c.targetAt x j with
      | none => .inl ()
      | some slot => .inr ((c.disk.boundary.idxOf slot : ℝ) / c.disk.filling.1)),
    (fun j => match c.targetAt x j.unpair.1, c.targetAt x j.unpair.2 with
      | some s, some t => .inr (if c.disk.boundary.idxOf s ≤ c.disk.boundary.idxOf t then 0 else 1)
      | _, _ => .inl ()))

def finitePrimary (x : PalmSample) (P unit : ℝ) : S12.PrimaryInput :=
  fun a => match finiteCaller x a with
    | none => .inl ()
    | some c => .inr (callerNode x.2.1 c (Encodable.encode a) P unit)

theorem descendCaller_nil {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1)) : descendCaller x c [] = some c := rfl

theorem detached_face_fresh {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (ST1.representative x.1.1))
    (a : PeelEvent (ST1.representative x.1.1)) (s runs)
    (h : a.step = .face s runs) : (detachedCaller x c a).fresh = true := by
  simp [detachedCaller, h, freshCaller]

end CriticalFK.I01
