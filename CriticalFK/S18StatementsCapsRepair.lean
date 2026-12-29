import CriticalFK.S18StatementsModification

noncomputable section
open Set MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- U9.4a (repaired), p.162. Finite safe caps and corridors retain positive
success probability. It is the CONDITIONAL SUCCESS KERNEL that is determined
by the two buffered fields; the sampled event retains its private randomness.
from: E9.5, E9_5_model, L8.8, P8.7, L2.10. -/
def U9_4a_repaired {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    {O : Window} (μ : Measure Ω) (d : Ω → P02.Distance O)
    (q : Fin 2 → Ω → O) (shortcut : Set Ω) (u : ℝ)
    (rectangle ambient : Set O) (fields : Ω → PlaneField × S10.AuxiliaryField)
    (buffer : ℕ → Window)
    (givenFields : Kernel (PlaneField × S10.AuxiliaryField) Ω) : Prop :=
  Measurable fields ∧ IsMarkovKernel givenFields ∧
    μ = (μ.map fields).bind givenFields ∧
    (∀ᵐ F ∂μ.map fields, ∀ᵐ ω ∂givenFields F, fields ω = F) ∧
    ∀ e : ℝ, 0 < e → ∃ (n bins : ℕ) (K p : ℝ)
      (cap safe : Fin bins → Fin 2 → Set O) (V S : Fin bins → Set O)
      (event : Fin bins → Set Ω),
      let determined : Set (PlaneField × S10.AuxiliaryField) := {F | ∃ wall side,
        S16.WholeWallAround F (Subtype.val '' ambient) (buffer n) wall side}
      0 < K ∧ 0 < p ∧
      (∀ b, IsOpen (V b) ∧ IsOpen (S b) ∧ rectangle ⊆ V b ∧
        IsCompact (closure (V b)) ∧ closure (V b) ⊆ S b ∧
        IsCompact (closure (S b)) ∧ closure (S b) ⊆ ambient) ∧
      (∀ b j, IsOpen (cap b j) ∧ IsOpen (safe b j) ∧
        IsCompact (closure (safe b j)) ∧ closure (safe b j) ⊆ cap b j ∧
        closure (cap b j) ⊆ V b) ∧
      (∀ b, Disjoint (closure (cap b 0)) (closure (cap b 1))) ∧
      ENNReal.ofReal p ≤ μ (⋃ b, event b) ∧
      (∀ b, MeasurableSet (event b) ∧
        event b ⊆ shortcut ∩ fields ⁻¹' determined ∧
        ∃ localProbability : S15.LocalPair (buffer n) → ℝ≥0∞,
          Measurable localProbability ∧
          ∀ᵐ F ∂μ.map fields, F ∈ determined →
            givenFields F (event b) = localProbability (S16.localFields (buffer n) F)) ∧
      ∀ b ω, ω ∈ event b →
        (∀ j, q j ω ∈ safe b j ∧ ∀ z ∈ safe b j,
          P02.internalDistance (d ω) (cap b j) z (q j ω) ≤ ENNReal.ofReal (e * u)) ∧
        P02.internalDistance (d ω) (V b) (q 0 ω) (q 1 ω) ≤ ENNReal.ofReal (K * u)

end CriticalFK.S18
