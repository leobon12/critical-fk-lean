import CriticalFK.S12DefsMosaics
import Mathlib.Data.Nat.Pairing

/-! Explicit sigma algebras on finite schedules and optional selections.
The code keeps length delimiters, including zero runs and empty lists. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CriticalFK.S12

def natListCode (xs : List ℕ) (n : ℕ) : ℕ :=
  if n = 0 then xs.length else xs[n - 1]?.getD 0

def coordinateCode : CoordinateKey → ℕ
  | .outer i => Nat.pair 0 i
  | .bridge i => Nat.pair 1 i
  | .freshMark b m => Nat.pair 2 (Nat.pair b m)
  | .sweepLeft i => Nat.pair 3 i
  | .sweepRight i => Nat.pair 4 i

abbrev InstructionCode := ℕ × (ℕ → ℕ) × (ℕ → ℝ)

def instructionCode : MosaicInstruction → InstructionCode
  | .sweep p w t => (0, natListCode [p, w], fun _ => t)
  | .designated p c (.bridge s j a) =>
      (1, natListCode [p, c, if s = .left then 0 else 1, j, a], fun _ => 0)
  | .designated p c (.face s k xs same) =>
      (2, natListCode ([p, c, if s = .left then 0 else 1, k, if same then 1 else 0] ++ xs),
        fun _ => 0)
  | .chunk p a b => (3, natListCode [p], fun n => if n = 0 then a else b)
  | .fresh p b m u => (4, natListCode [p, b, m], fun _ => u)
  | .terminal p w => (5, natListCode [p, w], fun _ => 0)

def Mosaic.code (H : Mosaic) :=
  (H.schedule.length,
    (fun n : ℕ => instructionCode (H.schedule[n]?.getD (.terminal 0 0))),
    natListCode (H.coordinates.first.map coordinateCode), H.coordinates.chunks,
    H.coordinates.sweeps, (fun n => (H.predecessor n).elim 0 (fun j => j + 1)),
    H.orientation, H.wrap)

instance : MeasurableSpace Mosaic := MeasurableSpace.comap Mosaic.code inferInstance

instance : MeasurableSpace (Option Mosaic) :=
  MeasurableSpace.comap (fun o : Option Mosaic =>
    match o with | none => (Sum.inl () : Unit ⊕ Mosaic) | some H => .inr H) inferInstance

def ChartSelection.Borel {I M : Type*} [MeasurableSpace I] [MeasurableSpace M]
    (s : ChartSelection I M) : Prop := Measurable (fun x : I × M => s.choose x.1 x.2)

/-- Explicit first-success convention. Both the candidate list and its tests
use only the permitted input and fresh marks. Failure returns the cemetery. -/
def selectMosaic {I M : Type*} (candidate : ℕ → I → M → Mosaic)
    (ok : I → M → ℕ → Prop) : ChartSelection I M :=
  ⟨fun input marks => if h : ∃ n, ok input marks n then
    some (candidate (Nat.find h) input marks) else none⟩

example : instructionCode (.sweep 0 0 1) ≠ instructionCode (.terminal 0 0) := by
  intro h
  have := congrArg Prod.fst h
  norm_num [instructionCode] at this
example : natListCode [0, 0] 0 = 2 := rfl
example : ChartSelection.Borel (ChartSelection.mk (fun _ : Unit => fun _ : Unit => none)) :=
  measurable_const
example {I M : Type*} (candidate : ℕ → I → M → Mosaic) (i : I) (m : M) :
    (selectMosaic candidate (fun _ _ _ => False)).choose i m = none := by
  simp [selectMosaic]

end CriticalFK.S12
