import CriticalFK.P488Space

/-! P488: the event that the piece of a jump is drawn from the bad set. -/
noncomputable section
open Set MeasureTheory
open scoped Classical unitInterval
namespace CriticalFK.P488
open S48

variable {Ω : Type} [MeasurableSpace Ω]

/-- The piece of the jump `m` is drawn from the bad set. -/
def badAt (s : ℕ → State → ℕ) (B : ℕ → Set (Ω × I)) (m : ℕ) : Set (State × (Seeds Ω × I)) :=
  {x | (S07.jumpEnumeration x.1.2 m).isSome ∧ (x.2.1.1 (.inl m), x.2.1.2 (s m x.1)) ∈ B (childAt x.1.1 (s m x.1))}

end CriticalFK.P488
