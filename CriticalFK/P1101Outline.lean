import CriticalFK.P1023Plan

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1101

/-- Uniform convergence on measurable events; no topology on the sample space. -/
def UniformLimit {X : Type} [MeasurableSpace X]
    (μ : ℕ → Measure X) (f : Set X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ A, MeasurableSet A →
    |(μ n A).toReal - f A| ≤ ε

/-- Real completeness, followed by the uniform Cauchy estimate. -/
def UniformCompletion : Prop := ∀ {X : Type} [MeasurableSpace X]
  (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)],
  (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N, tv (μ n) (μ m) < ε) →
  ∃ f : Set X → ℝ, UniformLimit μ f

/-- Uniform limits preserve finite additivity and continuity from below,
which gives a finite measure by Measure.ofMeasurable. -/
def UniformRealization : Prop := ∀ {X : Type} [MeasurableSpace X]
  (μ : ℕ → Measure X) [∀ n, IsFiniteMeasure (μ n)] (f : Set X → ℝ),
  UniformLimit μ f → ∃ ν : Measure X, IsFiniteMeasure ν ∧
    ∀ A, MeasurableSet A → (ν A).toReal = f A

theorem Gap2_of_outline (hc : UniformCompletion) (hr : UniformRealization) :
    P1023.Gap2 := by
  intro hF hC p
  have h (n : ℕ) : ∃ ν : ProbabilityMeasure (P1023.JointLocalSpace n),
      Tendsto (fun R => tv (P203.mixedDiskLocalLaw p R n) (ν : Measure _))
        atTop (𝓝 0) := by
    let μ := fun R => P203.mixedDiskLocalLaw p R n
    letI (R : ℕ) : IsFiniteMeasure (μ R) := P203.mixedDiskLocalLaw_finite hF p R n
    obtain ⟨f, hf⟩ := hc μ (hC p n)
    obtain ⟨ν, hν, he⟩ := hr μ f hf
    letI := hν
    have ht : Tendsto (fun R => tv (μ R) ν) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := hf (ε / 2) (half_pos hε)
      refine ⟨N, fun R hR => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Lib.N25_2.tv_nonneg]
      apply lt_of_le_of_lt (Lib.N25_2.tv_le ?_) (half_lt_self hε)
      intro A hA
      rw [he A hA]
      exact hN R hR A hA
    exact ⟨⟨ν, P203.jointLimit_probability hF p n ν ht⟩, ht⟩
  choose ν hν using h
  exact ⟨ν, hν⟩

end CriticalFK.P1101
