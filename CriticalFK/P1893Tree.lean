import CriticalFK.P1893Model

/-! P1893. A chart as it is prescribed before there is a map: the runs of the central ring and, for every caller, source, target list, steps with
the fillings of the disks cut off, and the rest (`Blueprint`). `Legal`: the walk of the two side lengths is allowed, the disks fit together, and
the targets are found in the lists. `Plays`: a map with this chart. Boundaries are lists of labels ("views"): v+1 is the slot number v of the
rim of the birth, counted from the source of the birth; 0 is a slot which was made later. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1893
open I01
open S08 (SlotFrame lengthStep)
open P1302 (callers childStep readsTarget)

/-- What is prescribed for one caller. A caller with an inherited list has source 0 and no own list. `steps`: as in `P1302.CallerCode`, with the point
disk in the place of a disk which is itself a caller. -/
structure Sheet where
  source : ℕ
  list : List ℕ
  steps : List (F14.Step × S08.Filling)
  rest : S08.Filling

/-- `born b`: number of the step at which the caller b leaves its parent. -/
structure Blueprint where
  runs : List ℕ
  born : S12.Address → ℕ
  sheet : S12.Address → Sheet

/-- The boundary of a new caller of size p with source i, read from its root. -/
def rimView (p i : ℕ) : List ℕ := (List.range p).map fun r => (r + p - i) % p + 1

/-- The two sides after a step (lengths as in `S08.lengthStep`). -/
def survivor (w : SlotFrame) : F14.Step → SlotFrame
  | .bridge s j => w.replace s ((w.sideList s).take ((w.sideList s).length - j - 2)) ((w.sideList s)[(w.sideList s).length - j - 2]?.getD 0)
  | .face s runs => if runs.length = 1 then w.replace s (w.sideList s).dropLast ((w.sideList s).getLast?.getD 0)
      else w.replace s (w.sideList s ++ List.replicate (runs.length - 2) 0) 0

/-- The boundary of the disk which a bridge cuts off, read from its root (the pinch). -/
def cutView (w : SlotFrame) : F14.Side → ℕ → List ℕ
  | .left, j => w.left.reverse.take j
  | .right, j => w.right.drop (w.right.length - j)

/-- The steps of a caller whose disks are callers. -/
def enteredOf (c : FiniteChartCode) (B : Blueprint) (a : S12.Address) : List ℕ :=
  (callers c).filterMap fun b => if b ≠ [] ∧ b ≠ [0] ∧ b.dropLast = a then some (B.born b) else none

/-- Boundary, birth, place of the target and states of every caller. -/
structure Views where
  view : S12.Address → List ℕ
  birth : S12.Address → S12.Address
  target : S12.Address → ℕ
  frame : S12.Address → ℕ → SlotFrame

structure Legal (c : FiniteChartCode) (B : Blueprint) (W : Views) : Prop where
  ring : 0 < B.runs.length
  roots : W.view [] = rimView B.runs.length (B.sheet []).source ∧ W.birth [] = [] ∧
    W.view [0] = rimView B.runs.sum (B.sheet [0]).source ∧ W.birth [0] = [0]
  own : ∀ a ∈ callers c, 0 < (W.view a).length ∧ (W.birth a = a → (B.sheet a).source < (W.view a).length ∧ ∀ v ∈ (B.sheet a).list, v < (W.view a).length) ∧
    (W.birth a ≠ a → (B.sheet a).source = 0 ∧ (B.sheet a).list = [])
  /-- the first entry of the list of the birth which the caller may take -/
  aim : ∀ a ∈ callers c, ((B.sheet a).steps ≠ [] ∨ H22.Shows c a (W.birth a)) → W.target a ≠ (B.sheet a).source ∧
    ∃ i v : ℕ, (B.sheet (W.birth a)).list[i]? = some v ∧ (W.view a)[W.target a]? = some (v + 1) ∧
      ∀ i' : ℕ, i' < i → ∀ v' : ℕ, (B.sheet (W.birth a)).list[i']? = some v' → ∀ r : ℕ, (W.view a)[r]? = some (v' + 1) → r = (B.sheet a).source
  start : ∀ a ∈ callers c, W.frame a 0 = frameAt (W.view a) (B.sheet a).source (W.target a)
  walk : ∀ a ∈ callers c, ∀ (t : ℕ) (e : F14.Step × S08.Filling), (B.sheet a).steps[t]? = some e → (lengthStep (W.frame a t).lengths e.1).isSome ∧
    W.frame a (t+1) = survivor (W.frame a t) e.1 ∧ (if t ∈ enteredOf c B a then e.2 = ⟨0, S03.pointDisk⟩ else e.2.1 = e.1.child)
  rest : ∀ a ∈ callers c, (B.sheet a).rest.1 =
    if (B.sheet a).steps = [] then (W.view a).length else (W.frame a (B.sheet a).steps.length).perimeter
  kids : ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ e : F14.Step × S08.Filling, (B.sheet b.dropLast).steps[B.born b]? = some e ∧
    match e.1 with
    | .face _ runs => W.view b = rimView runs.sum (B.sheet b).source ∧ W.birth b = b
    | .bridge s j => if ∃ v ∈ cutView (W.frame b.dropLast (B.born b)) s j, v ≠ 0
        then W.view b = cutView (W.frame b.dropLast (B.born b)) s j ∧ W.birth b = W.birth b.dropLast
        else W.view b = rimView j (B.sheet b).source ∧ W.birth b = b
  apart : ∀ b ∈ callers c, ∀ b' ∈ callers c, b ≠ [] → b ≠ [0] → b' ≠ [] → b' ≠ [0] → b.dropLast = b'.dropLast → B.born b = B.born b' → b = b'

/-- Numbers of the steps of one kind beyond the size θ, as in `mosaicJumpIndices`. -/
def bigSteps (w : List (F14.Step × S08.Filling)) (face : Bool) (θ : ℝ) : List ℕ :=
  (List.range w.length).filter fun i => match (w[i]?).map Prod.fst with
    | some (.bridge _ j) => !face ∧ θ < j
    | some (.face _ runs) => face ∧ θ < max runs.length runs.sum
    | none => false

/-- The name of each caller (kind, cutoff, rank) selects the step at which it is born. -/
def Selects (c : FiniteChartCode) (B : Blueprint) : Prop :=
  ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → ∃ f κ r, P1923.childName b = some (f, κ, r) ∧ 0 < κ ∧
    (bigSteps (B.sheet b.dropLast).steps f (κ * B.runs.length))[r]? = some (B.born b)

/-- The map y has the prescribed chart. -/
def Plays (c : FiniteChartCode) (B : Blueprint) (W : Views) (y : PalmSample) : Prop :=
  P1302.centralRuns y = B.runs ∧ ∀ a ∈ callers c, ∃ d, mosaicCaller y a = some d ∧
    (a ≠ [] → a ≠ [0] → childStep y a = some (B.born a)) ∧ poolBirth y a = W.birth a ∧ (d.fresh = true ↔ W.birth a = a) ∧
    P1302.codeOf y.2.1 d (B.sheet a).steps.length (enteredOf c B a) true false =
      ⟨(W.view a).length, if d.fresh = true then some (B.sheet a).source else none, none, (B.sheet a).steps, (B.sheet a).rest, enteredOf c B a⟩ ∧
    (d.fresh = true → P1920.slotsOf y.2.1 d (B.sheet a).list.length = (B.sheet a).list) ∧
    ((B.sheet a).steps ≠ [] ∨ H22.Shows c a (W.birth a) → P965.targetAt y a = W.target a)

/-- Same view, one label for each slot; the views of a new caller of size 5 with source 2. -/
example : rimView 5 2 = [4, 5, 1, 2, 3] := by decide
/-- The active slot has the label 1 (slot 0 of the rim), the target the label 4; the sides run from the target to the active slot. -/
example : frameAt (rimView 5 2) 2 0 = ⟨4, 1, [3, 2], [5]⟩ := by decide
/-- A bridge on the left which cuts off no slot, and one which cuts off one slot. -/
example : survivor ⟨9, 1, [7, 6, 5, 4], [8]⟩ (.bridge .left 0) = ⟨9, 5, [7, 6], [8]⟩ := by decide
example : survivor ⟨9, 1, [7, 6, 5, 4], [8]⟩ (.bridge .left 1) = ⟨9, 6, [7], [8]⟩ ∧ cutView ⟨9, 1, [7, 6, 5, 4], [8]⟩ .left 1 = [4] := by decide
/-- The same against the rule of the sources (`S08.bridgeSlots`): the paired slot is the one behind the disk cut off. -/
example : S08.bridgeSlots ⟨9, 1, [7, 6, 5, 4], [8]⟩ .left 1 5 = some ⟨9, 6, [7], [8]⟩ := by decide
example : S08.faceSlots ⟨9, 1, [7], [8]⟩ .left 3 [0, 0] false = some (survivor ⟨9, 1, [7], [8]⟩ (.face .left [2, 0, 1])) := by decide
example : S08.faceSlots ⟨9, 1, [7, 6], [8]⟩ .right 1 [] true = some (survivor ⟨9, 1, [7, 6], [8]⟩ (.face .right [2])) := by decide

end CriticalFK.P1893
