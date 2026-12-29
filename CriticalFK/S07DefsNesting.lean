import CriticalFK.S07DefsTiling
import CriticalFK.S10DefsCLE

/-! Coupling of the owner's nested CLE with the owner's iterated signed
layers of ONE real auxiliary distribution. This does not introduce a second
CLE law or a second GFF object. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S07

/-- Exact occurrence correspondence at every nesting depth. Labels accumulate
in the same real lift; they are not independently reduced modulo a period. -/
def SignedNesting (c : ℝ) (J : Fld dWin) (Γ : ST3.LoopCollection) : Prop :=
  ∃ (U : Node → Window) (A : Node → S10.Layer) (level : Node → ℝ)
    (present : Node → Bool),
    U [] = dWin ∧ level [] = c ∧ present [] = true ∧
    (∀ v, present v = true → A v = S10.twoValued (U v) (level v)
      (2 * S10.heightGap) (2 * S10.heightGap) (restrictField (U v) J)) ∧
    (∀ v n, present (v ++ [n]) = true ↔ present v = true ∧ S10.CellIndex (U v) (A v) n) ∧
    (∀ v n, present (v ++ [n]) = true →
      U (v ++ [n]) = S10.cell (U v) (A v) n ∧ level (v ++ [n]) = (A v).label n) ∧
    ∃ e : {p : Node × ℕ // present p.1 = true ∧ S10.CellIndex (U p.1) (A p.1) p.2} ≃
      ST3.Occurrence Γ,
      ∀ p, (ST3.occurrenceLoop (e p)).trace =
        frontier (onSphere (S10.cell (U p.val.1) (A p.val.1) p.val.2))

example (c : ℝ) (J : Fld dWin) (Γ : ST3.LoopCollection) (h : SignedNesting c J Γ) :
    ∃ U : Node → Window, U [] = dWin := by
  obtain ⟨U, A, level, present, hU, _⟩ := h
  exact ⟨U, hU⟩
end CriticalFK.S07
