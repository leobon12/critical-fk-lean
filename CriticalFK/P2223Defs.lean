import CriticalFK.I01DefsRingPanels
import CriticalFK.I01DefsPrimaryExtraction

/-! P2223: words of the proof of `P2178.Gap7`: the edge with a label, and the number of a base in a slice of a ring, counted from its begin or from its end. -/
set_option autoImplicit false
noncomputable section
open Set
namespace CriticalFK.P2223
open I01 S03

/-- The edge with the label ℓ. -/
def edge (x : PalmSample) (ℓ : ℕ) : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  ⋃ s : TutteSide (ST1.representative x.2.1.1.1), ⋃ _ : sideNumber s = ℓ, tutteSideTrace _ s

/-- The number of the base o in the slice (lo,hi), from its begin or from its end. -/
def place (d : Bool) (lo hi o : ℕ) : ℝ := if d then (o : ℝ) - lo else (hi : ℝ) - o

/-- One size: the numbers of the list F follow the bases of the slice (lo,hi) of the ring r, up to E. -/
structure Row (x : PalmSample) (r : RingPanel (ST1.representative x.2.1.1.1)) (d : Bool) (lo hi : ℕ) (E : ℝ) (F : List (ℕ × ℕ)) : Prop where
  sits : ∀ a ∈ F, ∃ o : ℕ, |place d lo hi o - a.2| ≤ E ∧ edge x a.1 ⊆ r.slice o (o + 1) ∧ (edge x a.1).Nonempty
  full : ∀ n : ℕ, n + lo < hi → ∃ a ∈ F, |(a.2 : ℝ) - n| ≤ E
  size : |(F.length : ℝ) - (hi - lo : ℕ)| ≤ E

end CriticalFK.P2223
