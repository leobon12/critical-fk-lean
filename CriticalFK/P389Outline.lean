import CriticalFK.S19StatementsRecurrence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Filter
open scoped Topology
namespace CriticalFK.P389
open S19

/-- A single majorant, independent of the perimeter band and recursion level. -/
def UniformEnvelope (e : Exponents) (c D : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ P > 1, ∀ scale L : ℝ,
    c * P ^ e.sigma ≤ scale → 0 ≤ L → L ≤ D * Real.log P →
    ∀ p k N : ℕ, InPerimeterBand P k p →
      (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P →
      L * Real.exp ((e.b - 1) * N) / proposedBound e scale k N ≤ f P ∧
      ((1 - e.delta) * Real.log P ≤ (k + N : ℝ) →
        (1 + timeWidth (F14.segmentBudget p) N) * L / proposedBound e scale k N ≤ f P)

/-- The compiled outline: construct one vanishing envelope for both ratios.
The construction uses a linear bound on the integer segment budget, the
positive exponent gap, and elementary exponential comparisons. -/
theorem terminal_at_parameters {e : Exponents} {c D : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hb : UniformEnvelope e c D f) :
    ∀ ε > 0, ∃ P₀ > 1, ∀ P ≥ P₀, ∀ scale L : ℝ,
      c * P ^ e.sigma ≤ scale → 0 ≤ L → L ≤ D * Real.log P →
      ∀ p k N : ℕ, InPerimeterBand P k p →
        (k + N : ℝ) ≤ (1 - e.delta / 2) * Real.log P →
        L * Real.exp ((e.b - 1) * N) / proposedBound e scale k N < ε ∧
        ((1 - e.delta) * Real.log P ≤ (k + N : ℝ) →
          (1 + timeWidth (F14.segmentBudget p) N) * L / proposedBound e scale k N < ε) := by
  intro ε hε
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hf.eventually (gt_mem_nhds hε))
  refine ⟨max 2 R, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro P hP scale L hs hL hLD p k N hp hN
  have hP1 : 1 < P := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hP)
  have hsmall := hR P ((le_max_right _ _).trans hP)
  obtain ⟨hi, ht⟩ := hb P hP1 scale L hs hL hLD p k N hp hN
  exact ⟨hi.trans_lt hsmall, fun hterm => (ht hterm).trans_lt hsmall⟩

end CriticalFK.P389
