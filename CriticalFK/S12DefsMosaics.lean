import CriticalFK.S12DefsCoordinates
import CriticalFK.S08DefsSlots
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Finite schedules and chart support, pp.111–112. The slot interpreter is
S08's, imported here; this file defines only S12 schedules and their readouts. -/
noncomputable section
open MeasureTheory Set
namespace CriticalFK.S12

inductive MosaicInstruction where
  | sweep (polygon rawPiece : ℕ) (duration : ℝ)
  | designated (polygon child : ℕ) (step : S08.SlotInstruction)
  | chunk (ring : ℕ) (lo hi : ℝ)
  | fresh (polygon birth mark : ℕ) (fraction : ℝ)
  | terminal (polygon rawPiece : ℕ)

def MosaicInstruction.polygon : MosaicInstruction → ℕ
  | .sweep p _ _ => p
  | .designated p _ _ => p
  | .chunk p _ _ => p
  | .fresh p _ _ _ => p
  | .terminal p _ => p

def MosaicInstruction.isTerminal : MosaicInstruction → Bool
  | .terminal _ _ => true
  | _ => false

def MosaicInstruction.Interior : MosaicInstruction → Prop
  | .sweep _ _ t => 0 < t
  | .chunk _ a b => 0 ≤ a ∧ a < b ∧ b ≤ 1
  | .fresh _ _ _ u => 0 < u ∧ u < 1
  | _ => True

structure Mosaic where
  schedule : List MosaicInstruction
  coordinates : CoordinateSchema
  /-- Explicit shared-prefix genealogy, identified by operation numbers. -/
  predecessor : ℕ → Option ℕ
  orientation : ℕ → Bool
  /-- Fixed wrap lifts, not floors of varying continuous positions. -/
  wrap : ℕ → ℤ

def Mosaic.Interior (H : Mosaic) : Prop := ∀ op ∈ H.schedule, op.Interior

def Mosaic.NoTerminalReuse (H : Mosaic) : Prop :=
  ∀ i j (hi : i < H.schedule.length) (hj : j < H.schedule.length), i < j →
    (H.schedule[i]).isTerminal = true →
    (H.schedule[i]).polygon ≠ (H.schedule[j]).polygon

def Mosaic.Ordered (H : Mosaic) : Prop :=
  ∀ i j, H.predecessor i = some j → j < i ∧ i < H.schedule.length

def emptyMosaic : Mosaic := ⟨[], ⟨[], 0, 0⟩, fun _ => none, fun _ => false, fun _ => 0⟩

/-- A chart is selected only from primary/embedded input and fresh marks.
No microscopic cost argument is available to this function. -/
structure ChartSelection (Input Marks : Type*) where
  choose : Input → Marks → Option Mosaic

def positiveChartSupport {Marks : Type*} [MeasurableSpace Marks]
    (ν : Measure Marks) (good : Set Marks) : Prop := 0 < ν good ∧ ν good < ⊤

/-- A positive finite restriction is normalized; outside that domain the value
is zero. Normalization never asserts existence of positive support. -/
def normalizeRestriction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) : Measure X :=
  if 0 < μ A ∧ μ A < ⊤ then (μ A)⁻¹ • μ.restrict A else 0

/-- Ordered jump selection keeps its multiplicity; it is not a probability
law until its finite positive mass has been checked. -/
def countedLaw {X Marks : Type*} [MeasurableSpace X] [MeasurableSpace Marks]
    (μ : Measure X) (selections : X → List Marks) : Measure (X × Marks) :=
  μ.bind (fun x => (selections x).foldr
    (fun m ν => Measure.dirac (x, m) + ν) 0)

example : emptyMosaic.Interior := by simp [Mosaic.Interior, emptyMosaic]
example : emptyMosaic.Ordered := by simp [Mosaic.Ordered, emptyMosaic]
example : emptyMosaic.NoTerminalReuse := by
  simp [Mosaic.NoTerminalReuse, emptyMosaic]
example {X : Type*} [MeasurableSpace X] (A : Set X) :
    normalizeRestriction (0 : Measure X) A = 0 := by simp [normalizeRestriction]

end CriticalFK.S12
