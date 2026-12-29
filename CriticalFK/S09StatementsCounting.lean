import CriticalFK.S09DefsCounting
import CriticalFK.S09StatementsSampling

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- U5.19a count stability, p.85. All loops are tested, not just the central
mark. True boundary area is zero and cutoffs avoid EVERY limiting loop.
from: P5_18, P5_9, P3_1, U5_16c, P5_17, UniformSmallBalls. -/
def QualifyingCountConvergence : Prop :=
  ∀ (μ : ℕ → Measure ST3.Sphere) (ν : Measure ST3.Sphere)
    (Γ : ℕ → ST3.LoopCollection) (Δ : ST3.LoopCollection)
    (l : ℕ → ST3.Loop → ℝ) (k : ST3.Loop → ℝ),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
    FiniteWeakly μ ν → (∀ z, ν {z} = 0) → LengthMatching Γ Δ l k →
    (∀ n i, (ST3.occurrenceLoop (Γ := Γ n) i).IsSimple ∧
      (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop i).trace) →
    (∀ i : ST3.Occurrence Δ, (ST3.occurrenceLoop i).IsSimple ∧
      (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop i).trace ∧
      ν (ST3.occurrenceLoop i).trace = 0) →
    ∀ a b δ, 0 < a → a < b → 0 < δ → δ < 1 / 2 →
    (∀ i : ST3.Occurrence Δ,
      k (ST3.occurrenceLoop i) ≠ a ∧ k (ST3.occurrenceLoop i) ≠ b ∧
      ν (S08.sideDomain (ST3.occurrenceLoop i) false) ≠ ENNReal.ofReal δ ∧
      ν (S08.sideDomain (ST3.occurrenceLoop i) true) ≠ ENNReal.ofReal δ) →
    (qualifyingLoops ν Δ k a b δ).Finite ∧
    ∀ᶠ n in atTop, (qualifyingLoops (μ n) (Γ n) (l n) a b δ).Finite ∧
      qualifyingCount (μ n) (Γ n) (l n) a b δ = qualifyingCount ν Δ k a b δ

/-- U5.19a, p.85: entire qualifying-count stability and exact inverse
counting bias. No factor two is added for the fair side mark.
from: QualifyingCountConvergence, InverseCounting, P5_9, P3_1. -/
def U5_19a : Prop := QualifyingCountConvergence ∧ InverseCounting

end CriticalFK.S09
