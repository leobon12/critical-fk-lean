import CriticalFK.S19DefsCircuits

/-! Repair of the primal-circuit readout: a two-dart traversal of a bridge
is not a simple circuit. The original file is retained for the audit. -/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

def IsSimplePrimalCircuit {n : ℕ} (s : FiniteSample n) (w : List (FiniteDart n)) : Prop :=
  IsPrimalCircuit s w ∧ (w.map Prod.fst).Nodup

def SmallPrimalCircuits {Ω : Type} [MeasurableSpace Ω]
    (J : JointExtraction Ω) (μ : Measure Ω) (b : ℕ → ℝ) : Prop :=
  ∀ᵐ ω ∂ μ, ∀ z : ST1.Sphere, ∀ U : Set ST1.Sphere, IsOpen U → z ∈ U →
    ∀ ε > 0, ∀ F : Finset ST1.Sphere, (∀ f ∈ F, f ∉ U) →
      ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ ∀ᶠ n in atTop,
        ∃ w : List (FiniteDart (J.index n)), ∃ O : Set ST1.Sphere,
          IsSimplePrimalCircuit (J.sample n ω) w ∧ IsOpen O ∧ IsConnected O ∧
          frontier O = circuitTrace (J.sample n ω) w ∧
          {y | ST1.rho z y < r} ⊆ O ∧ closure O ⊆ U ∧
          (w.length : ℝ) ≤ ε * b (J.index n) ∧
          ∀ y ∈ circuitTrace (J.sample n ω) w, ∀ f ∈ F, δ ≤ ST1.rho y f

example (n : ℕ) (s : FiniteSample n) (a : FiniteDart n) :
    ¬ IsSimplePrimalCircuit s [a, ST1.edgeFlip (size n) a] := by
  intro h
  have hn := h.2
  simpa [ST1.edgeFlip] using hn

example (n : ℕ) (s : FiniteSample n) : ¬ IsSimplePrimalCircuit s [] := by
  simp [IsSimplePrimalCircuit, IsPrimalCircuit]

end CriticalFK.S19
