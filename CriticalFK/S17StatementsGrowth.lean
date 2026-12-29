import CriticalFK.S17DefsExtraction
import CriticalFK.F11Records

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- L9.3 growth, p.159. Every deterministic threshold extraction is covered by
the same full-vector compactness/cover contract. The input is the original joint
raw winding/traversal law, so a favorable random subsequence cannot be substituted.
from: L9.2, U9.uniform, U9.regularization, U9.traversal, U9.retest, E9.1,
U9.offset, U9.mesh. No initial-growth, no-first-failure, or escape conclusion
is an assumption. -/
def L9_3_growth : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (ν : ℕ → Measure (ℝ≥0∞ × ℝ≥0∞))
    (g : S15.ShellGeometry) (s : S15.Shell) (ξ q a b ε : ℝ),
    0 < ξ → 0 < q → q < 1 / 8 → 0 < a → 0 < b → 0 < ε → ε < 1 / 4 →
    (∀ j, IsProbabilityMeasure (ν j)) →
    ScaleCompactness (Ω := Ω) O W ν g s ξ (1 / 10) q a b →
      F11.LowerGrowth (S18.A (fun j => (ν j).map Prod.fst) ε) ξ

/-- E9.2, p.159. General deterministic record lemma, including explicit running
records and simultaneous fixed-offset ratios. Natural subtraction is used only
eventually after the record index exceeds the fixed offset.
from: L9.3 growth; proved general tools: F11.diagonal_records, F11.record_scales. -/
def E9_2 : Prop :=
  ∀ (A : ℕ → ℝ) (ξ : ℝ), 0 < ξ → (∀ j, 0 < A j) → F11.LowerGrowth A ξ →
    ∃ r : ℕ → ℕ, StrictMono r ∧
      (∀ n, F11.IsScaleRecord A (F11.recordExponent ξ n) (r n)) ∧
      (∀ i : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        A (r n - i) / A (r n) ≤ S18.weight ξ (i : ℤ) + ε) ∧
      ∀ i : ℕ, limsup (fun n => A (r n - i) / A (r n)) atTop ≤ S18.weight ξ (i : ℤ)

/-- L9.3, p.159: exponential growth and the deterministic record selection.
The latter is stated generally, so it can be instantiated with the quantile
sequence without assuming another named proposition inside this proposition.
from: L9_3_growth, E9.2. -/
def L9_3 : Prop := L9_3_growth ∧ E9_2

end CriticalFK.S17
