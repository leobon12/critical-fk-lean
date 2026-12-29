import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Order.LiminfLimsup

/-! Explicit interfaces for the abstract parts of Lemmas 9.2 and 9.3.
No FK law or geometric shell realization is postulated here. -/
namespace CriticalFK.F11

open Filter

/-- The reference length unit at a nonnegative backward offset. -/
noncomputable def shellWeight (ξ : ℝ) (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-ξ * (i : ℝ))

/-- Exponential lower growth, with the constant and initial index allowed to
depend on the exponent. This makes the first sentence of Lemma 9.3 precise. -/
def LowerGrowth (A : ℕ → ℝ) (ξ : ℝ) : Prop :=
  ∀ σ : ℝ, 0 < σ → σ < ξ →
    ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ j ≥ J, c * (2 : ℝ) ^ (σ * (j : ℝ)) ≤ A j

/-- A record of the sequence after dividing by exponential growth. -/
def IsScaleRecord (A : ℕ → ℝ) (σ : ℝ) (j : ℕ) : Prop :=
  ∀ i ≤ j, A i / (2 : ℝ) ^ (σ * (i : ℝ)) ≤
    A j / (2 : ℝ) ^ (σ * (j : ℝ))

/-- Simultaneous shell success at every point of a specified compact set.
`hole n s` incorporates the central-hole clearance; `good n s` is the event
that all upper/lower/reference tests at this shell succeed. -/
def shellCoverEvent {Ω X : Type*} (K : Set X) (shells : ℕ → Finset ℕ)
    (hole : ℕ → ℕ → Set X) (good : ℕ → ℕ → Set Ω) (n : ℕ) : Set Ω :=
  {ω | ∀ x ∈ K, ∃ s ∈ shells n, x ∈ hole n s ∧ ω ∈ good n s}

end CriticalFK.F11
