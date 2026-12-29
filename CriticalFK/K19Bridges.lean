import CriticalFK.K19
import CriticalFK.P2051Plan
import CriticalFK.P2046Goals

/-! K19: what the clause "no piece stands twice in a group" of `FiniteChartCode.Separable` gives to the plans P2051 and P2046. Every scene which fits and every case is plain,
so the hypotheses `Plain` and `PlainCase` of the pieces of P2051 are free, and of `P2051.Gap8` only the half (a), the sides of the rings, is left (`Gap8_of_sides`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.K19
open I01 P1856 P2051

/-- A scene which fits has no doubled piece in its block. -/
theorem plain_of {S : Scene} (h : S.Fit) : Plain S := block_nodup h.1.1 _

/-- A case has no doubled piece in its block. -/
theorem plain_case (C : Case) : PlainCase C := block_nodup C.sep _

/-- Two places of the block of a fitting scene with the same piece are the same place (for `P2046.Gap1`: a disk, a sweep, a ring belongs to one place). -/
theorem member_unique {S : Scene} (h : S.Fit) {k l i : ℕ} (hk : member S k = some i) (hl : member S l = some i) : k = l :=
  place_unique h.1.1 hk hl

/-- The window for scenes with all rings on the same side; nothing is said about doubled pieces. -/
def SidedWindow (C : Case) : Prop := ∀ Z₁ Z : Set ℂ, Inside Z₁ Z → ∀ ε : ℝ, 0 < ε → C.Forces Z fun S S' => Sided S S' → S.Few S' ε Z₁

theorem sided_of_plain {C : Case} (h : PlainWindow C) : SidedWindow C := by
  intro Z₁ Z hZ ε hε bound θ hθ
  obtain ⟨η, hη, H⟩ := h Z₁ Z hZ ε hε bound θ hθ
  refine ⟨η, hη, H.mono fun j hj => (measure_mono ?_).trans hj⟩
  rintro s ⟨hs, Λ, S', c, c', hn⟩
  exact ⟨hs, Λ, S', c, c', fun hf => hn (hf (plain_of c.fit) (plain_of c'.fit))⟩

/-- **`P2051.Gap8` from its half (a)**: the half (b), codes with doubled pieces, is empty now. -/
theorem Gap8_of_sides (H : Base → P1856.Gap5 → P1856.Gap6 → (∀ C : Case, SidedWindow C) → ∀ C : Case, C.Window) : CriticalFK.P2051.Gap8 :=
  fun hB g5 g6 h => H hB g5 g6 fun C => sided_of_plain (h C)

end CriticalFK.K19
#print axioms CriticalFK.K19.Gap8_of_sides
#print axioms CriticalFK.K19.member_unique
