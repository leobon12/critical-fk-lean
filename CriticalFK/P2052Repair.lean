import CriticalFK.P1856Plan
import CriticalFK.P2051Defs

/-! P2052: repaired text of `P1856.Gap8`. The raw block does not show how many inner bases of the central ring stand before its first outer base
(`actualChunkRuns` gives a + b for the word F^a T F^b T ...). So two scenes with the same data can differ in the place of ONE triangle, the first outer one, and `Case.Exact` fails there.
Repair: the two scenes are compared only if this number, the `head`, is the same. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P2247
open I01 P1856 P2051

/-- No step is left out near Z: two open bases which are glued together are used up by one piece of the block, either at two of its slots, or by a bridge, whose raw input holds the two (different) labels; and the central ring begins with a slice whose text begins with `.start`. -/
structure Closed (S : Scene) (Z : Set ℂ) : Prop where
  used : ∀ t, (S.tile t ∩ pt '' Z).Nonempty → Op S t → Op S (opp S t) → ∃ k,
    (∃ y n y' n', Slot S k y n (label S t) ∧ Slot S k y' n' (label S (opp S t))) ∨
    ((∃ a ε, request S k = some (.bridge a ε)) ∧ (∃ y p, (label S t,p) ∈ port S k false y) ∧ ∃ y p, (label S (opp S t),p) ∈ port S k false y)
  start : ∀ k p t u, S.piece k = some p → p.request = .central t u → p.outerStart = 0 → t = .start

end CriticalFK.P2247

namespace CriticalFK.P2052
open I01 P1856

/-- Number of inner bases of the central ring before its first outer base, if the block holds the slice which begins at the marked link; else 0. -/
def head (S : Scene) : ℕ :=
  if ∃ k p, S.piece k = some p ∧ (∃ t u, p.request = .central t u) ∧ p.outerStart = 0 then
    ((List.finRange (centralPanel S.real.sample).length).takeWhile fun i => !(centralPanel S.real.sample).outerBase i).length
  else 0

/-- `P1856.Case.Exact` for scenes with the same head, and only against scenes which leave no step out: the reader takes only such scenes as candidates. -/
def ExactR (C : Case) : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → C.Forces Z fun S S' => head S = head S' → P2247.Closed S' Z → S.Alike S' Z₁

/-- The repaired text of `P1856.Gap8`. -/
def Gap8R : Prop := Base → CriticalFK.P1856.Gap5 → (∀ C : Case, C.Window) → ∀ C : Case, ExactR C

theorem exactR_of {C : Case} (h : C.Exact) : ExactR C := by
  intro Z₁ Z hZ bound θ hθ
  obtain ⟨η, hη, H⟩ := h Z₁ Z hZ bound θ hθ
  refine ⟨η, hη, H.mono fun j hj => (measure_mono ?_).trans hj⟩
  rintro s ⟨hs, Λ, S', c, c', hn⟩
  exact ⟨hs, Λ, S', c, c', fun h => hn fun _ _ => h⟩

end CriticalFK.P2052
