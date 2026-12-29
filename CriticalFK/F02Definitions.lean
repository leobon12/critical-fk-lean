import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
Definitions for the Flajolet–Odlyzko input to Lemma 3.4 (paper, pp. 30–31).
The singularity is normalized to 1. Lemma 3.6 uses Fourier inversion, not
a parameter-uniform instance of this transfer theorem.
-/

noncomputable section

open Complex Filter Asymptotics
open scoped Topology

namespace CriticalFK.F02

/-- The indented disc. Its admissible parameters satisfy `1 < R` and
`0 < θ < π / 2`. In particular it contains the whole open unit disc. -/
def deltaDomain (R θ : ℝ) : Set ℂ :=
  {z | ‖z‖ < R ∧ z ≠ 1 ∧ |arg (1 - z)| < Real.pi - θ}

/-- Approach 1 within the indented disc, uniformly in its angular variable. -/
def atSingularity (R θ : ℝ) : Filter ℂ := 𝓝[deltaDomain R θ] 1

/-- Actual Taylor coefficients, not an unrelated sequence of formal coefficients. -/
def coefficient (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n f 0 / (n.factorial : ℂ)

/-- Principal branches; only used locally near 1. This expression need not
be holomorphic at 0, because its logarithm vanishes there. -/
def singularModel (α β : ℝ) (z : ℂ) : ℂ :=
  (1 - z) ^ (α : ℂ) * (-log (1 - z)) ^ (β : ℂ)

/-- An analytic-at-zero model for finite singular expansions. For `R < 2`,
the logarithmic factor has positive real part throughout the indented disc.
The constant log 4 does not change the leading transfer equivalent. -/
def regularizedModel (α β : ℝ) (z : ℂ) : ℂ :=
  (1 - z) ^ (α : ℂ) * ((Real.log 4 : ℂ) - log (1 - z)) ^ (β : ℂ)

/-- The real coefficient scale. Values at 0 and 1 are irrelevant at `atTop`. -/
def coefficientScale (α β : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-α - 1) * (Real.log n) ^ β

/-- A finite expansion with arbitrary real powers and logarithmic powers. -/
def finiteModel {ι : Type*} (s : Finset ι) (c : ι → ℂ) (α β : ι → ℝ)
    (z : ℂ) : ℂ := ∑ i ∈ s, c i * regularizedModel (α i) (β i) z

end CriticalFK.F02
