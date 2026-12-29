import CriticalFK.S17StatementsGrowth

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- L9.3 growth, p.159, repaired generic interface.
The winding law must be asymptotically finite and have no mass at zero. These
are precisely the mesh/topological obligations behind the paper's high quantile.
from: L9.2, U9.uniform, U9.regularization, U9.traversal, U9.retest, E9.1,
U9.offset, U9.mesh. No growth or first-failure hypothesis is supplied. -/
def L9_3_growth_repaired : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞))
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ q a b ε : ℝ),
    0 < ξ → 0 < q → q < 1 / 8 → 0 < a → 0 < b → 0 < ε → ε < 1 / 4 →
    (∀ j, IsProbabilityMeasure (ν j)) →
    (∀ j, ν j {z | z.1 = 0} = 0) →
    Tendsto (fun j => ν j {z | z.1 < ∞}) atTop (𝓝 1) →
    ScaleCompactness (Ω := Ω) O W ν g s ξ (1 / 10) q a b →
      F11.LowerGrowth (S18.A (fun j => (ν j).map Prod.fst) ε) ξ

/-- L9.3, p.159, final repaired aggregate. from: L9_3_growth_repaired, E9.2. -/
def L9_3_repaired : Prop := L9_3_growth_repaired ∧ E9_2

end CriticalFK.S17
