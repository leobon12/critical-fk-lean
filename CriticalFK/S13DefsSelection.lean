import CriticalFK.S09DefsComparison
import CriticalFK.S12DefsMosaics

/-! Countable success selection uses the already owned least-index operation.
Only input and neutral marks are arguments; there is no payload argument. -/
noncomputable section
open Set
namespace CriticalFK.S13

def selectedChart {X Marks : Type*} (library : ℕ → S12.Mosaic)
    (success : X × Marks → ℕ → Prop) (z : X × Marks) : Option S12.Mosaic :=
  (S09.firstAccept (success z)).map library

def successPiece {X : Type*} (success : X → ℕ → Prop) (k : ℕ) : Set X :=
  {x | S09.firstAccept (success x) = some k}

example {X Marks : Type*} (library : ℕ → S12.Mosaic) (z : X × Marks) :
    selectedChart library (fun _ _ => False) z = none := by
  simp [selectedChart, S09.firstAccept]

example {X : Type*} (good : X → ℕ → Prop) (k : ℕ) (x : X) :
    x ∈ successPiece good k ↔ S09.firstAccept (good x) = some k := Iff.rfl

end CriticalFK.S13
