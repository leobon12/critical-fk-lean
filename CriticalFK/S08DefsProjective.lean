import CriticalFK.S08DefsRouteTrees
import Mathlib.MeasureTheory.Constructions.Polish.Basic

noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace CriticalFK.S08

/-- This applies to Polish codes of COMPACT PRETERMINAL observations, not to
a topology forcing convergence of killed-path lifetimes. All finite Boolean
combinations and finite observation vectors are present in these marginals. -/
def ProjectiveCouplingPrinciple : Prop :=
  ∀ (E : Type) [TopologicalSpace E] [MeasurableSpace E] [PolishSpace E] [BorelSpace E],
    ∀ μ : ℕ → (k : ℕ) → Measure (Fin k → E),
    ∀ ν : (k : ℕ) → Measure (Fin k → E),
      (∀ n k, IsProbabilityMeasure (μ n k)) → (∀ k, IsProbabilityMeasure (ν k)) →
      (∀ n k, (μ n (k + 1)).map (fun x (i : Fin k) => x i.castSucc) = μ n k) →
      (∀ k, (ν (k + 1)).map (fun x (i : Fin k) => x i.castSucc) = ν k) →
      (∀ k, S03.WeakLimit (fun n => μ n k) (ν k)) →
      ∃ Q : Measure ((ℕ → ℕ → E) × (ℕ → E)), IsProbabilityMeasure Q ∧
        (∀ n k, Q.map (fun x (i : Fin k) => x.1 n i) = μ n k) ∧
        (∀ k, Q.map (fun x (i : Fin k) => x.2 i) = ν k) ∧
        ∀ᵐ x ∂Q, ∀ i, Tendsto (fun n => x.1 n i) atTop (𝓝 (x.2 i))

end CriticalFK.S08
