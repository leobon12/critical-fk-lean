import CriticalFK.F14Definitions
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Occurrence operations, pp. 71–72. These manipulate boundary occurrences,
not graph vertices. `F14.Step.Valid` is the later balanced rule and is deliberately
not used: here the component containing the target is retained. -/
namespace CriticalFK.S08
open CriticalFK.F14

/-- Stable names for occurrences; repeated intrinsic vertices remain possible. -/
structure SlotFrame where
  target : ℕ
  active : ℕ
  left : List ℕ
  right : List ℕ
  deriving DecidableEq, Repr

def SlotFrame.slots (b : SlotFrame) : List ℕ :=
  b.target :: (b.left ++ [b.active] ++ b.right.reverse)

def SlotFrame.Valid (b : SlotFrame) : Prop := b.slots.Nodup

def SlotFrame.perimeter (b : SlotFrame) : ℕ := b.left.length + b.right.length + 2

def SlotFrame.sideList (b : SlotFrame) : Side → List ℕ
  | .left => b.left
  | .right => b.right

def SlotFrame.replace (b : SlotFrame) (s : Side) (xs : List ℕ) (a : ℕ) : SlotFrame :=
  match s with
  | .left => { b with left := xs, active := a }
  | .right => { b with right := xs, active := a }

/-- `none` means stop BEFORE touching the target. The paired occurrence is
checked against the exposed bridge incidence, not inferred from a vertex name. -/
def bridgeSlots (b : SlotFrame) (s : Side) (j paired : ℕ) : Option SlotFrame := do
  if b.active = b.target then none else do
    let xs := b.sideList s
    if j + 2 ≤ xs.length then do
      let duplicate ← xs[xs.length - j - 1]?
      let a ← xs[xs.length - j - 2]?
      if duplicate = paired ∧ paired ≠ b.target ∧ a ≠ b.target then
        some (b.replace s (xs.take (xs.length - j - 2)) a)
      else none
    else none

/-- The exposed replacement list is ordered from the old chosen-side tip
 toward the unchanged-side endpoint. Its last slot is the new active slot. -/
def faceSlots (b : SlotFrame) (s : Side) (k : ℕ)
    (replacement : List ℕ) (oldEndpointsCoincide : Bool) : Option SlotFrame := do
  if b.active = b.target then none else do
    let xs := b.sideList s
    if k = 1 then
      if oldEndpointsCoincide ∧ replacement = [] then do
        let a ← xs.getLast?
        if a = b.target then none else some (b.replace s xs.dropLast a)
      else none
    else if 2 ≤ k ∧ replacement.length = k - 1 ∧ b.target ∉ replacement then do
      let a ← replacement.getLast?
      some (b.replace s (xs ++ replacement.dropLast) a)
    else none

/-- Side lengths include neither the active nor the target slot. -/
structure SideLengths where
  left : ℕ
  right : ℕ
  deriving DecidableEq, Repr

def SideLengths.get (b : SideLengths) : Side → ℕ
  | .left => b.left
  | .right => b.right

def SideLengths.set (b : SideLengths) (s : Side) (v : ℕ) : SideLengths :=
  match s with
  | .left => { b with left := v }
  | .right => { b with right := v }

def SideLengths.perimeter (b : SideLengths) : ℕ := b.left + b.right + 2

def SlotFrame.lengths (b : SlotFrame) : SideLengths := ⟨b.left.length, b.right.length⟩

/-- Total length update. A monogon needs an available adjacent ordinary slot. -/
def lengthStep (b : SideLengths) (a : Step) : Option SideLengths :=
  match a with
  | .bridge s j => if j + 2 ≤ b.get s then
      some (b.set s (b.get s - j - 2)) else none
  | .face s runs => if 0 < runs.length ∧ 2 ≤ b.get s + runs.length then
      some (b.set s (b.get s + runs.length - 2)) else none

def runLengths : SideLengths → List Step → Option SideLengths
  | b, [] => some b
  | b, a :: w => (lengthStep b a).bind (fun c => runLengths c w)

def Admissible (b : SideLengths) (w : List Step) : Prop := (runLengths b w).isSome

/-- Exposed incidence data, including the monogon endpoint test. -/
inductive SlotInstruction where
  | bridge (side : Side) (detached paired : ℕ)
  | face (side : Side) (degree : ℕ) (replacement : List ℕ) (coincide : Bool)
  deriving DecidableEq, Repr

def applySlot (b : SlotFrame) : SlotInstruction → Option SlotFrame
  | .bridge s j p => bridgeSlots b s j p
  | .face s k xs c => faceSlots b s k xs c

/-- Histories are finite and expose only the supplied incidence instructions. -/
def exploreSlots : SlotFrame → List SlotInstruction → List SlotFrame
  | b, [] => [b]
  | b, a :: w => b :: match applySlot b a with
      | none => []
      | some c => exploreSlots c w

/-- Right bridge tracking is the reflection of F14's exact left rule. -/
def bridgeOccurrence (b : SideLengths) (s : Side) (j : ℕ) (o : Occurrence) :
    Option Occurrence :=
  match s with
  | .left => bridgeTrack b.left b.right j o
  | .right => (bridgeTrack b.right b.left j ⟨o.side.other, o.height⟩).map
      (fun p => ⟨p.side.other, p.height⟩)

/-- Detached heights are based at the old endpoint, in reverse gluing order. -/
def detachedHeight (b : SideLengths) (s : Side) (h : ℕ) : ℕ := b.get s - h

/-- Choose the nearest base, resolving ties by the first occurrence in the
specified cyclic ordering. Empty perimeters return zero; no existence assumed. -/
def nearestBase (counts : List ℕ) (height : ℕ) : ℕ :=
  ((List.range counts.length).filter (fun i => (counts.take (i + 1)).sum ≤ height)).length

example : lengthStep ⟨2, 0⟩ (.bridge .left 0) = some ⟨0, 0⟩ := by decide
example : lengthStep ⟨0, 1⟩ (.face .left [0]) = none := by decide
example : lengthStep ⟨1, 0⟩ (.face .left [0]) = some ⟨0, 0⟩ := by decide
example : lengthStep ⟨0, 0⟩ (.face .right [0, 0]) = some ⟨0, 0⟩ := by decide
example : bridgeOccurrence ⟨4, 3⟩ .left 0 ⟨.left, 3⟩ = some ⟨.right, 3⟩ := by decide
example : bridgeSlots ⟨0, 9, [1, 2], []⟩ .left 0 2 = some ⟨0, 1, [], []⟩ := by decide
example : faceSlots ⟨0, 9, [1], []⟩ .left 1 [] true = some ⟨0, 1, [], []⟩ := by decide
example : faceSlots ⟨0, 9, [], []⟩ .left 2 [10] false = some ⟨0, 10, [], []⟩ := by decide
example : exploreSlots ⟨0, 0, [], []⟩ [.bridge .left 0 1] = [⟨0, 0, [], []⟩] := by decide
example : nearestBase [2, 1] 0 = 0 := by decide

end CriticalFK.S08
