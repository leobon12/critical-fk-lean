import CriticalFK.S04DefsLimits
import CriticalFK.P06Definitions
import MoT.S03F1

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.S04

/-- The reflected Dirichlet construction of the mixed half-disk field. -/
def mixedLaw (x r : ℝ) : Measure (Fld (halfBallW x r)) :=
  (gffLaw (ballW x r) (fun _ => 0)).map (S03F1.evenFld (halfBallW x r))

def compactSup (K : Set ℂ) (f : ℂ → ℝ) : ℝ := sSup ((fun z => |f z|) '' K)

/-- Moment estimates allow correlated corrections, with all exponential
moments of the compact supremum. Continuity alone is not a moment hypothesis. -/
def ControlledCorrection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (K : Set ℂ) (u : Ω → ℂ → ℝ) : Prop :=
  Measurable (fun p : Ω × ℂ => u p.1 p.2) ∧
  (∀ᵐ ω ∂P, ContinuousOn (u ω) K) ∧
  ∀ q : ℝ, 0 < q → ∫⁻ ω, ENNReal.ofReal (Real.exp (q * compactSup K (u ω))) ∂P < ⊤

/-- Nonempty compact intervals, strictly inside the diameter. -/
def InnerInterval (x r a b : ℝ) : Prop := 0 < r ∧ x - r < a ∧ a < b ∧ b < x + r

/-- Neumann covariance pinned at the radius-four reference semicircle.
The even extension lets `quantumCircle` read actual semicircle averages. -/
def pinnedKernel (z w : ℂ) : ℝ :=
  S03F1.kerH z w + 2 * Real.log (max 4 ‖z‖) +
    2 * Real.log (max 4 ‖w‖) - 2 * Real.log 4

def pinnedLaw : Measure PlaneField := gaussField ⊤ pinnedKernel

def semicircleAverage (h : PlaneField) (t x : ℝ) : ℝ :=
  quantumCircle h (x : ℂ) (Real.exp (-t))

def averageVariance (t x : ℝ) : ℝ :=
  ∫ h, (semicircleAverage h t x) ^ 2 ∂pinnedLaw

/-- Endpoint Gaussian tilt; each (λ,t,x) gives a separate law. -/
def gaussianTilt (lam t x : ℝ) : Measure PlaneField :=
  pinnedLaw.withDensity fun h => ENNReal.ofReal
    (Real.exp (lam * semicircleAverage h t x - lam ^ 2 * averageVariance t x / 2))

def testInterval : Set ℝ := Icc (-1 / 2) (1 / 2)
def enlargedInterval : Set ℝ := Icc (-1) 1

def oscillation (A : ℝ) (n : ℕ) (x : ℝ) (h : PlaneField) : ℝ :=
  sSup ((fun z => |semicircleAverage h n z - semicircleAverage h n x|) ''
    (enlargedInterval ∩ Icc (x - A * Real.exp (-(n : ℝ))) (x + A * Real.exp (-(n : ℝ)))))

def barrier (y : ℝ) : Set PlaneField :=
  {h | ∀ n : ℕ, 1 ≤ n → ∀ x ∈ enlargedInterval, semicircleAverage h n x ≤ 2 * n + y}

def coarseMass (γ t x a b : ℝ) (h : PlaneField) : ℝ≥0∞ :=
  boundaryInitial γ (univ : Set ℝ) (restrictField hWin h)
    (Ioo (x + a * Real.exp (-t)) (x + b * Real.exp (-t))) /
  ENNReal.ofReal (Real.exp ((γ / 2) * (semicircleAverage h t x - Q γ * t)))

/-- A concrete Whitney decomposition of the unit boundary patch. Natural
heights 2^-n avoid integer rounding of exp(n); the same physical scales are
used in the barrier comparisons. Cell counts are exactly 2^n. -/
def whitneyCell (n i : ℕ) : Set ℂ :=
  {z | -(1 / 2 : ℝ) + (i : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ z.re ∧
    z.re ≤ -(1 / 2 : ℝ) + (i + 1 : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ∧
    (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ z.im ∧ z.im ≤ (2 : ℝ) ^ (-(n : ℤ))}

def boundaryLayer (N : ℕ) : Set ℂ := ⋃ n ≥ N, ⋃ i < 2 ^ n, whitneyCell n i

def halfAreaBelow (γ : ℝ) (h : PlaneField) : Measure ℂ :=
  CriticalFK.S01.normalizedChaos γ (restrictField hWin h)

def slab (a b : ℝ) : Set ℂ := {z | a ≤ z.re ∧ z.re ≤ b ∧ 0 ≤ z.im ∧ z.im ≤ Real.pi}

def radialMinimum (a : ℝ) (w : TwoSided) (k : ℤ) : ℝ :=
  sInf (radialDeficit a w '' Icc (k : ℝ) (k + 1))

example (x : ℝ) (h : PlaneField) : semicircleAverage h 0 x = quantumCircle h (x : ℂ) 1 := by
  simp [semicircleAverage]
example (N n i : ℕ) (hn : N ≤ n) (hi : i < 2 ^ n) :
    whitneyCell n i ⊆ boundaryLayer N := by
  intro z hz
  exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hn, mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, hz⟩⟩⟩⟩
example (a : ℝ) (w : TwoSided) : radialDeficit a w 0 = -hat 2 a w 0 := rfl

end CriticalFK.S04
