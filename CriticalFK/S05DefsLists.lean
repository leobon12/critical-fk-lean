import CriticalFK.S05Defs

/-! Explicit chronological finite lists for length-observable selections.
The order compares time first, then false before true at a simultaneous jump.
An infinite-window fallback is the empty list; finiteness is a separate
proposition for positive thresholds and finite horizons. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.S05

def jumpWindow (z : LengthPath) (M : ℝ≥0) (ε : ℝ) : Set (ℝ≥0 × Bool) :=
  {p | p.1 ∈ Ioc 0 M ∧ ε < |sideValue (jump z p.1) p.2|}

def jumpOrder (a b : ℝ≥0 × Bool) : Bool :=
  if a.1 = b.1 then !a.2 || b.2 else decide (a.1 < b.1)

def thresholdList (z : LengthPath) (M : ℝ≥0) (ε : ℝ) : List (ℝ≥0 × Bool) :=
  if h : (jumpWindow z M ε).Finite then h.toFinset.toList.mergeSort jumpOrder else []

example (z : LengthPath) (ε : ℝ) : jumpWindow z 0 ε = ∅ := by
  ext p
  simp [jumpWindow]
example (t : ℝ≥0) : jumpOrder (t, false) (t, true) = true := by simp [jumpOrder]
example (t : ℝ≥0) : jumpOrder (t, true) (t, false) = false := by simp [jumpOrder]

end CriticalFK.S05
