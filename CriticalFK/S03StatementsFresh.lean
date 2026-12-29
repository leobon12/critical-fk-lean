import CriticalFK.S03DefsFresh
import CriticalFK.S03StatementsCombinatorics

noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S03

/-- U3.fresh, pp.28–29. General countable-skeleton factorization lemma, with
ALL holes jointly independent, and its exact-volume restriction. Repair G1/G5:
condition on exposed data only and retain the full product. The atom factor is
an explicit property of the supplied skeleton/gluing map, not a theorem assumed
of S03 disks. S08's concrete observation extractor is not yet provided; this is
the general interface using exactly its required property. Countable stopped
skeletons and independent randomized decisions are included via the factor c.
from: U3_gasketWeights, E3_3 for concrete gluing; boltzmann_probability. -/
def U3_fresh : Prop := ∀ (S : Type) [Countable S],
  letI : MeasurableSpace S := ⊤
  ∀ (j : S → ℕ) (p : ∀ s, Fin (j s) → ℕ) (x : ℝ), 0 < x → x ≤ X →
  ∀ (μ : Measure (Σ s, Fillings (p s))) (C : S → ℝ≥0∞),
    IsProbabilityMeasure μ →
    (∀ s D, μ {⟨s,D⟩} = C s * ∏ i, diskWeight x (D i)) →
    ∀ s, 0 < μ {q | q.1 = s} →
      skeletonConditional μ s = fillingLaw (p s) x ∧
      (∀ N : ℤ, 0 < (fillingLaw (p s) x) {D | (fillingVolume D : ℤ) = N} →
        let ν := (skeletonConditional μ s).restrict {D | (fillingVolume D : ℤ) = N}
        (ν univ)⁻¹ • ν = exactFillingLaw (p s) x N)

/-- L3.2, pp.28–29. Slitting, gasket weights, exact recursion, and the joint
fresh-filling law (with the general observation interface explained above).
from: E3_2, U3_gasketWeights, E3_3, U3_fresh. -/
def L3_2 : Prop := E3_2 ∧ U3_gasketWeights ∧ E3_3 ∧ U3_fresh
end CriticalFK.S03
