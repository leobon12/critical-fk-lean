import CriticalFK.P1946Tour

/-! P1946: `P1854.Gap7` with the one missing clause, and how the old constant follows after the correction of `P1854.RayFacts`. -/
set_option autoImplicit false
noncomputable section
open IGBlueprint hiding Side
namespace CriticalFK.P1946
open S07 P1854
open S48 (sideAddress)

/-- The clause `begins` of the corrected `P1854.RayFacts`: the lengths of the ray start at (p, 1 - p). -/
def Begins (d : S05.D) (h : Fld dWin) (p : ℝ) : Prop :=
  sidePath (branchPath (ray d h p)) .left 0 = p ∧ sidePath (branchPath (ray d h p)) .right 0 = 1 - p

/-- `Starts` is this clause for every ray of `NodesAt.ray`, word for word. -/
theorem starts_iff (S : Scene) (τ : Tapes) : Starts S τ ↔ ∀ A j, (giftAt S τ A).Left (τ A.1).1 j →
    Begins ((giftAt S τ A).start (τ A.1).1 A.2) (giftAt S τ A).field ((giftAt S τ A).place (τ A.1).1 j) := Iff.rfl

/-- **`P1854.Gap7`, repaired**: the only change is the hypothesis `Starts S τ`. -/
def Gap7Repaired : Prop := ∀ (S : Scene) (τ : Tapes) (D : K13.Data), Shape S → NodesAt S τ → Starts S τ → CallersAt S τ → DataFits S τ D →
  ∃ V, K13.IsTour D V ∧ ∀ A : Adr, State S τ D A (V (sideAddress A.1 A.2))

theorem Gap7_repaired : Gap7Repaired := gap7_starts

/-- The old constant, once the hypotheses of `Gap7` give the clause (after the correction: `fun _ _ _ hN A j h => (hN.ray A j h).begins`). -/
theorem Gap7_from (h : ∀ (S : Scene) (τ : Tapes), Shape S → NodesAt S τ → Starts S τ) : CriticalFK.P1854.Gap7 :=
  fun S τ D hS hN hC hD => gap7_starts S τ D hS hN (h S τ hS hN) hC hD

end CriticalFK.P1946
#print axioms CriticalFK.P1946.Gap7_repaired
#print axioms CriticalFK.P1946.Gap7_from
