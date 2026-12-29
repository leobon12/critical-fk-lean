import CriticalFK.S08DefsSlots
import Mathlib.Basic.Countable.Defs
import Mathlib.Tactic.DeriveCountable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! Buffered records, pp.185–187. `Raw` is the owner's complete decorated
filling, not its perimeter or its area. No assertion about its law is a field.
Integer names always denote occurrences, including both traversals of a bridge.
The records have the discrete sigma algebra. -/
namespace CriticalFK.S20

deriving instance Countable for F14.Side
deriving instance Countable for F14.Step

/-- A retained move, with its entire attached raw filling and exact incidence
table. The table includes root sectors and boundary-only bridge occurrences. -/
structure RetainedMove (Raw : Type*) where
  step : F14.Step
  filling : Raw
  slots : List ℕ
  pairings : List (ℕ × ℕ)
  rotations : List (List ℕ)
  rootSectors : List ℕ
  deriving Countable

/-- Moves at the successive integer times beginning at `first`. -/
structure RawBlock (Raw : Type*) where
  first : ℤ
  moves : List (RetainedMove Raw)
  deriving Countable

def RawBlock.last {Raw : Type*} (w : RawBlock Raw) : ℤ := w.first + w.moves.length

/-- The two chunks have SEPARATE exact inner anchors. Their omitted middle
is not reconstructed from an asymptotic slope-one assertion. -/
structure SeamChunk where
  outerAnchor : ℤ
  innerAnchor : ℤ
  runs : List ℕ
  outerSlots : List ℕ
  innerSlots : List ℕ
  pairing : List (ℕ × ℕ)
  corners : List (ℕ × ℕ)
  deriving Countable, DecidableEq

inductive TransferKind
  | none | positive | negative | initialWall | survivor
  deriving Countable, DecidableEq

/-- All color, orientation and prescription choices are finite tags. -/
structure RecordTags where
  transfer : TransferKind
  coordinate : Fin 2
  direction : Bool
  reversed : Bool
  color : Bool
  prescription : ℕ
  deriving Countable, DecidableEq

structure BufferedRecord (Raw : Type*) where
  before : RawBlock Raw
  after : RawBlock Raw
  /-- First index: pre/post inner cut; second: h or -b. -/
  mainOffsets : Fin 2 → Fin 2 → ℤ
  seam : Option (SeamChunk × SeamChunk)
  directIntervals : List (List ℕ)
  helper : Option (RawBlock Raw)
  /-- Measured from the respective left and right anchors, also after consumption. -/
  helperOffsets : Fin 2 → ℤ
  tags : RecordTags
  deriving Countable

instance {Raw : Type*} : MeasurableSpace (BufferedRecord Raw) := ⊤
instance {Raw : Type*} : MeasurableSingletonClass (BufferedRecord Raw) :=
  ⟨fun _ => trivial⟩

/-- A dummy is a separate atom; an inaccessible query is never conditioned on. -/
abbrev MaskedRecord (Raw : Type*) := Option (BufferedRecord Raw)

/-- Rational cutoffs give a countable exhaustion of strict regimes. Units are
arguments of compatibility, and may be noninteger. -/
structure RecordRegime where
  eta : ℚ
  outerBefore : ℚ
  outerAfter : ℚ
  helperEta : ℚ
  helperOuter : ℚ
  v : ℚ
  D : ℚ
  exterior : ℚ
  separation : ℚ
  inset : ℚ
  deriving Countable, DecidableEq

def RecordRegime.Valid (c : RecordRegime) : Prop :=
  0 < c.eta ∧ c.eta < min c.outerBefore c.outerAfter ∧
  0 < c.helperEta ∧ c.helperEta < c.helperOuter ∧
  0 < c.v ∧ 20 * c.v < c.D ∧ 10 * c.D < c.exterior ∧
  2 * c.D < c.separation ∧ 0 < c.inset ∧ 10 * c.inset < c.v

/-- Integer observations of OMITTED data. These are data, not proofs that the
buffers or the closed-star conclusion hold. The supplying exploration owns
their calculation from its word and occurrence transport. -/
structure BufferData where
  centralOscillation : ℕ
  helperOscillation : ℕ
  helperDisplacement : ℤ
  outerClearance : Fin 4 → ℤ
  intactLeft : ℕ
  intactRight : ℕ
  workingSeparation : ℕ
  center : ℤ
  segmentEnd : ℤ
  gridRadius : ℕ
  endpointStrip : ℕ
  deriving Countable

/-- Quantitative omitted-data inequalities defining a completion. `inset`
tightens every spatial inequality before a lower comparison is attempted. -/
def Buffered (c : RecordRegime) (r P : ℝ) (z : BufferData)
    (withHelper withTransfer inset : Bool) : Prop :=
  let e : ℝ := if inset then c.inset else 0
  0 < r ∧ 0 < P ∧
  (z.centralOscillation : ℝ) < ((c.v : ℝ) / 5 - e) * P ∧
  (withHelper = true →
    (z.helperOscillation : ℝ) < ((c.v : ℝ) / 5 - e) * P ∧
    |(z.helperDisplacement : ℝ)| < ((c.v : ℝ) / 10 - e) * P) ∧
  (∀ i, ((c.exterior : ℝ) + e) * P < (z.outerClearance i : ℝ)) ∧
  (withTransfer = true →
    ((c.D : ℝ) + e) * P < (z.intactLeft : ℝ) ∧
    ((c.D : ℝ) + e) * P < (z.intactRight : ℝ) ∧
    ((c.separation : ℝ) + e) * P < (z.workingSeparation : ℝ)) ∧
  (z.gridRadius : ℝ) < (c.eta : ℝ) * r ∧
  (z.endpointStrip : ℝ) + (c.outerBefore : ℝ) * r < (z.center : ℝ) ∧
  (z.center : ℝ) + (c.outerAfter : ℝ) * r + z.endpointStrip < (z.segmentEnd : ℝ)

/-- The completion class uses the supplied owner's realization predicate and
actual record/omitted-data readers. It imposes no incidence certificate. -/
def completions {Raw M : Type*} (realizes : M → Prop)
    (read : M → BufferedRecord Raw) (omitted : M → BufferData)
    (c : RecordRegime) (r P : ℝ) (R : BufferedRecord Raw) : Set M :=
  {m | realizes m ∧ read m = R ∧
    Buffered c r P (omitted m) R.helper.isSome (decide (R.tags.transfer ≠ .none)) false}

def emptyRecord (Raw : Type*) : BufferedRecord Raw :=
  ⟨⟨0, []⟩, ⟨0, []⟩, fun _ _ => 0, none, [], none, fun _ => 0,
    ⟨.none, 0, false, false, false, 0⟩⟩

example : (emptyRecord Unit).before.last = 0 := rfl
example : (emptyRecord Unit).helper = none := rfl
example : Nonempty (BufferedRecord Unit) := ⟨emptyRecord Unit⟩

namespace Sanity
def regime : RecordRegime := ⟨1, 2, 2, 1, 2, 1, 100, 1001, 1000, 1/100⟩
def buffers : BufferData := ⟨0, 0, 0, fun _ => 1002, 0, 0, 0, 1000, 3000, 0, 0⟩
example : regime.Valid := by norm_num [RecordRegime.Valid, regime]
example : Buffered regime 100 1 buffers false false false := by
  norm_num [Buffered, regime, buffers]
end Sanity
example {Raw M : Type*} (read : M → BufferedRecord Raw) (b : M → BufferData)
    (c : RecordRegime) (r P : ℝ) (R : BufferedRecord Raw) :
    completions (fun _ => False) read b c r P R = ∅ := by
  ext m
  simp [completions]

def transferClass : TransferKind → Fin 3
  | .none | .initialWall => 0
  | .positive => 1
  | .negative | .survivor => 2

end CriticalFK.S20
