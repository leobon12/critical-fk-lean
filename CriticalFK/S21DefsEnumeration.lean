import CriticalFK.S21DefsEvents
import CriticalFK.S21DefsMeasurable

/-! Exact finite fixed-code enumeration, pp.199–202. No unknown small-step
state q is enumerated: a representative is the first state or follows a forced
move. Equal forced indices automatically form one sharing group. The supplied
layout is the deterministic decoding of base/row labels from witness tags. -/
noncomputable section
open scoped BigOperators ENNReal Topology Classical
namespace CriticalFK.S21

structure AddressLayout (d m : ℕ) where
  baseTime : Fin d → ℤ
  linkDepth : Fin m → ℕ
  source : Fin m → Fin d
  sourceCoord : Fin m → Fin 2
  targetCoord : Fin m → Fin 2

def AddressLayout.depth {d m : ℕ} (a : AddressLayout d m) (J : ℕ) : Fin (d + m) → ℕ :=
  Fin.addCases (fun _ => J) a.linkDepth

structure ExactAssignment (m H budget : ℕ) where
  forced : Fin m → Option (Fin H)
  bin : Fin m → Fin (budget + 1)
  deriving Fintype, DecidableEq

instance {d m : ℕ} : MeasurableSpace (AddressLayout d m) := ⊤
instance {m H budget : ℕ} : MeasurableSpace (ExactAssignment m H budget) := ⊤
instance {m H budget : ℕ} : DiscreteMeasurableSpace (ExactAssignment m H budget) :=
  ⟨fun _ => trivial⟩

def terminalIndex {R J d m A B : ℕ} (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (e : Fin m) : ℤ :=
  gridBox s.T U 0 * (R : ℤ) ^ a.linkDepth e + (c.terminal (Fin.natAdd d e)).val
def firstTerminalState {R J d m A B : ℕ} (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (e : Fin m) : ℤ :=
  max 0 ⌈U + terminalIndex c a s U e * s.r (a.linkDepth e)⌉
def lastTerminalState {R J d m A B : ℕ} (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (H : ℕ) (e : Fin m) : ℤ :=
  min (H : ℤ) (⌈U + (terminalIndex c a s U e + 1) * s.r (a.linkDepth e)⌉ - 1)

def ExactAssignment.representative {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (e : Fin m) : ℤ :=
  match q.forced e with
  | none => firstTerminalState c a s U e
  | some k => (k.val : ℤ) + 1

def ExactAssignment.leaves {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) : Leaves (d + m) :=
  ⟨Fin.addCases a.baseTime (q.representative c a s U), a.depth J⟩

def ExactAssignment.indices {m H budget : ℕ} (q : ExactAssignment m H budget) : Finset (Fin H) :=
  Finset.univ.filter fun k => ∃ e, q.forced e = some k
def ExactAssignment.group {m H budget : ℕ} (q : ExactAssignment m H budget)
    (k : Fin H) : Finset (Fin m) := Finset.univ.filter fun e => q.forced e = some k
def ExactAssignment.groups {m H budget : ℕ} (q : ExactAssignment m H budget) :
    Finset (Finset (Fin m)) := q.indices.image q.group

def ExactAssignment.Valid {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) : Prop :=
  R = s.R ∧ J = s.J ∧ c.Valid (a.depth J) ∧
  (∀ i, 0 ≤ a.baseTime i ∧ a.baseTime i ≤ H) ∧
  (∀ e, 0 ≤ q.representative c a s U e ∧ q.representative c a s U e ≤ H) ∧
  (∀ e k, q.forced e = some k →
    firstTerminalState c a s U e ≤ k.val ∧
    (k.val : ℤ) + 1 ≤ lastTerminalState c a s U H e) ∧
  Encodes c (q.leaves c a s U) s U ∧ (∑ e, (q.bin e).val) ≤ budget

def exactAssignments {R J d m A B : ℕ} (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (H budget : ℕ) :
    Finset (ExactAssignment m H budget) :=
  Finset.univ.filter fun q => q.Valid c a s U

def ExactAssignment.graph {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U C L : ℝ) : EqualityData (d + m) m where
  leaves := q.leaves c a s U
  bases := Finset.univ.image (Fin.castAdd m)
  row e := ⟨Fin.castAdd m (a.source e), Fin.natAdd d e, a.sourceCoord e,
    a.targetCoord e, a.linkDepth e,
    rowTolerance C (s.P (a.linkDepth e)) L (q.bin e).val, (q.bin e).val⟩

/-- Actual raw events: each forced group is a single ordinary move, and the
recorded bins equal the actual erased-range bins in their terminal boxes. -/
def ExactAssignment.ForcedAndBins {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U : ℝ) (w : Fin H → Fin 2 × ℤ) : Prop :=
  (∀ e k, q.forced e = some k → s.P (a.linkDepth e) < |((w k).2 : ℝ)|) ∧
  ∀ e, (q.bin e).val = erasureBin (erasureSize (wordPath w)
    (firstTerminalState c a s U e) (lastTerminalState c a s U H e) (s.P (a.linkDepth e)))

/-- One full joint raw integral; F contains the selected shell and fresh
auxiliary tests. Equality and F are evaluated on the same word. -/
def ExactAssignment.mass {R J d m A B H budget : ℕ}
    (q : ExactAssignment m H budget) (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U C L : ℝ)
    (F : (Fin H → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rawIntegral H fun w => if q.ForcedAndBins c a s U w ∧
    RowsHold (wordPath w) (q.graph c a s U C L) then F w else 0

def exactCodeMass {R J d m A B : ℕ} (c : AddressCode R J (d + m) A B)
    (a : AddressLayout d m) (s : Scales) (U C L : ℝ) (H budget : ℕ)
    (F : ExactAssignment m H budget → (Fin H → Fin 2 × ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ q ∈ exactAssignments c a s U H budget, q.mass c a s U C L (F q)

/-- Full distinct-time gaps; duplicate labels are removed only for this sort. -/
def fullGaps {n : ℕ} (F : Leaves n) : List (ℤ × ℤ) :=
  let ts := (Finset.univ.image F.time).sort (· ≤ ·)
  ts.zip ts.tail

/-- The designated least regular center, once per node and level. -/
def regularCenters {n : ℕ} (F : Leaves n) (s : Scales) : Finset (Fin n × Fin (s.J + 1)) :=
  Finset.univ.filter fun z =>
    F.center (s.r z.2) s.R z.2 (F.node (s.r z.2) z.1) = some z.1

def emptyAssignment (H budget : ℕ) : ExactAssignment 0 H budget := ⟨Fin.elim0, Fin.elim0⟩
def sharedAssignment : ExactAssignment 2 1 0 := ⟨fun _ => some 0, fun _ => 0⟩
example (H budget : ℕ) : (emptyAssignment H budget).indices = ∅ := by
  simp [ExactAssignment.indices]
example : fullGaps emptyLeaves = [] := by simp [fullGaps]
example {m H budget : ℕ} (q : ExactAssignment m H budget) (e : Fin m) (k : Fin H) :
    e ∈ q.group k ↔ q.forced e = some k := by simp [ExactAssignment.group]
example : (sharedAssignment.group 0).card = 2 := by
  simp [ExactAssignment.group, sharedAssignment]
example : sharedAssignment.indices.card = 1 := by
  simp [ExactAssignment.indices, sharedAssignment, Finset.filter_singleton]
example {m H budget : ℕ} (A : Set (ExactAssignment m H budget)) : MeasurableSet A := trivial

end CriticalFK.S21
