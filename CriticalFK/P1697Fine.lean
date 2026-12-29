import CriticalFK.P560Plan

/-! P1697: `P560.Gap8` with the two clauses which `P560.LabelFine` does not contain. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1697
open I01 P1163 P560

/-- Side length of the route at time zero, from the source counterclockwise to the target. -/
def leftOf (v : Unit ⊕ S12.PrimaryNode) : ℝ := v.elim (fun _ => 0) fun v => v.2.2.2.2.2.2.1 0 0

/-- The order entry of the labels i and j at a: 0 if i does not come after j. -/
def orderAt (t : S12.PrimaryInput) (a : S12.Address) (i j : ℕ) : ℕ :=
  (t a).elim (fun _ => 0) fun v => (v.2.2.2.2.2.2.2.2 (Nat.pair i j)).elim (fun _ => 0) id

/-- The two clauses which are to be added to `P560.LabelFine`. `aim`: the target does not lie at the first slot of the boundary list.
`outside`: labels which are not on the boundary have the same (last) place in the order. -/
structure Aimed (t : S12.PrimaryInput) : Prop where
  aim : ∀ a, ∀ k : ℤ, sourceOf (t a) * P594.perimOf (t a) + leftOf (t a) ≠ k * P594.perimOf (t a)
  outside : ∀ a i j, ¬ Present t a i → ¬ Present t a j → orderAt t a i j = 0

/-- `P560.Gap8` for trees with these two clauses. When `P560.LabelFine` has them, `P560.Gap8` follows at once. -/
def Gap8Repaired : Prop :=
  Gap1 → ∀ c : FiniteChartCode, c.Separable → ∀ e P x m P' x' m' t t' C f f', Twin c e P x m P' x' m' t t' C f f' →
    Aimed t → Aimed t' →
    headOf (subtree (f e) t) = headOf (subtree (f' e) t') → pathOf (subtree (f e) t) = pathOf (subtree (f' e) t') →
    childrenOf (subtree (f e) t) = childrenOf (subtree (f' e) t') → labelsOf (subtree (f e) t) = labelsOf (subtree (f' e) t')

end CriticalFK.P1697
