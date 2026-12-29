import CriticalFK.S18Defs
import CriticalFK.S17DefsPorts

/-! S18's optima applied to the canonical S17 comparisons. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S18

/-- The upper admissible set contains finite factors only. An empty set has
optimum infinity; infinity itself is not used in an upper path budget. -/
def upperFactor {Ω O W} [MeasurableSpace Ω] (laws : Set (Measure Ω))
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) : ℝ≥0∞ :=
  upperOptimum (fun C => ∃ a : ℝ≥0, C = a ∧ ∀ μ ∈ laws, S17.Upper μ E d a)

def lowerFactor {Ω O W} [MeasurableSpace Ω] (laws : Set (Measure Ω))
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) : ℝ≥0∞ :=
  lowerOptimum (fun c => ∃ a : ℝ≥0, c = a ∧ ∀ μ ∈ laws, S17.Lower μ E d a)

/-- Both comparisons, on one common event, with an honest finite factor.
This is a conclusion predicate, not an admissibility assumption on a model. -/
def RigidAt {Ω O W} [MeasurableSpace Ω] (laws : Set (Measure Ω))
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) (a : ℝ≥0) : Prop :=
  upperFactor laws E d = a ∧ lowerFactor laws E d = a ∧
    ∀ μ ∈ laws, ∀ᵐ ω ∂μ, S17.UpperAt E (d ω) a ω ∧ S17.LowerAt E (d ω) a ω

theorem rigidAt_factors {Ω O W} [MeasurableSpace Ω] (laws : Set (Measure Ω))
    (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) (a : ℝ≥0)
    (h : RigidAt laws E d a) : lowerFactor laws E d = upperFactor laws E d := by
  exact h.2.1.trans h.1.symm

/-- A_N quantile bands; atoms are permitted. -/
def QuantileBands (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) : Prop :=
  ∀ᶠ j in atTop,
    ENNReal.ofReal (1 - 2 * ε) ≤ ν j (Iic (ENNReal.ofReal (2 * A ν ε j))) ∧
    ENNReal.ofReal (ε / 2) ≤ ν j (Ici (ENNReal.ofReal (A ν ε j / 2)))

/-- Strict retest includes a probability margin and a budget margin. The owner
supplies the narrower-band traversal law, so geometry is not silently dropped. -/
def StrictTraversalRetest (τ : ℕ → Measure ℝ≥0∞) (a : ℕ → ℝ)
    (ε d : ℝ) : Prop :=
  ∃ slack : ℝ, 0 < slack ∧ slack < ε ∧ ∀ᶠ j in atTop,
    ENNReal.ofReal (1 - ε + slack) ≤
      τ j (Ici (ENNReal.ofReal ((1 + slack) * d * a j)))

theorem quantileBands_of_eventually {ν : ℕ → Measure ℝ≥0∞} {ε : ℝ}
    (h : ∀ᶠ j in atTop,
      ENNReal.ofReal (1 - 2 * ε) ≤ ν j (Iic (ENNReal.ofReal (2 * A ν ε j))) ∧
      ENNReal.ofReal (ε / 2) ≤ ν j (Ici (ENNReal.ofReal (A ν ε j / 2)))) :
    QuantileBands ν ε := h

end CriticalFK.S18
