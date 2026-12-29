import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Concrete analytic objects for pp. 29–31. No partition functions or map axioms. -/
noncomputable section

open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

/-- Expectation in the uniform angle parametrization of the arcsine law. -/
def angleAverage (f : ℝ → ℝ) : ℝ := (2 / π) * ∫ θ in 0..π / 2, f θ

/-- Its square has the arcsine law on `[A,B]` when `0 ≤ A < B`. -/
def arcSqrt (A B θ : ℝ) : ℝ := sqrt (A * cos θ ^ 2 + B * sin θ ^ 2)

def moment (A B : ℝ) (j : ℤ) : ℝ := angleAverage (fun θ => arcSqrt A B θ ^ j)

def cutRoot (A B t : ℝ) : ℝ := sqrt ((t - A) * (B - t))

/-- The right side of (3.4), including its zero endpoint values. -/
def inversionDensity (A B t : ℝ) : ℝ :=
  cutRoot A B t / (2 * π) * angleAverage (fun θ => 1 / (arcSqrt A B θ + sqrt t))

/-- Symmetric removal of a radius-`ε` interval about the singularity. -/
def truncatedHilbert (A B : ℝ) (r : ℝ → ℝ) (t ε : ℝ) : ℝ :=
  (∫ s in A..t - ε, r s / (s - t)) + ∫ s in t + ε..B, r s / (s - t)

def HilbertEquation (A B c : ℝ) (r : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo A B,
    Tendsto (truncatedHilbert A B r t) (𝓝[>] 0) (𝓝 ((c - sqrt t) / 2))

def densityMass (A B : ℝ) (r : ℝ → ℝ) : ℝ :=
  ∫ t in A..B, r t / (2 * sqrt t)

/-- Moments of the original `y = c - √t` cut, not arcsine moments. -/
def diskMoment (A B c : ℝ) (p : ℕ) : ℝ :=
  ∫ t in A..B, (c - sqrt t) ^ p * inversionDensity A B t / (2 * sqrt t)

def Jplus (σ : ℝ) : ℝ := angleAverage (fun θ => arcSqrt σ 1 θ)

def Jminus (σ : ℝ) : ℝ := angleAverage (fun θ => 1 / arcSqrt σ 1 θ)

def cStar : ℝ := sqrt 8

def hPolynomial (A B u : ℝ) : ℝ := -u ^ 3 + (A + B) * u - A * B / u

/-- Principal square root and principal logarithm are used for continuation. -/
def complexJplus (σ : ℂ) : ℂ :=
  (2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
    Complex.sqrt (σ * (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2)

def complexJminus (σ : ℂ) : ℂ :=
  (2 / (π : ℂ)) * ∫ θ : ℝ in 0..π / 2,
    1 / Complex.sqrt (σ * (cos θ : ℂ) ^ 2 + (sin θ : ℂ) ^ 2)

def deltaOfSigma (σ : ℂ) : ℂ := σ * (complexJminus σ / complexJplus σ) ^ 2

/-- Punctured sectors; convergence in this filter is uniform over the sector. -/
def slitSector (ε : ℝ) : Set ℂ := {z | z ≠ 0 ∧ |z.arg| < π - ε}

def sectorFilter (ε : ℝ) : Filter ℂ := 𝓝[slitSector ε] 0

def smallSector (ε R : ℝ) : Set ℂ := slitSector ε ∩ Metric.ball 0 R

/-- The functions have ratio tending to one, in every fixed slit sector. -/
def SectorEquivalent (f g : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < π → Asymptotics.IsEquivalent (sectorFilter ε) f g

def complexC (δ : ℂ) : ℂ := (cStar : ℂ) / Complex.sqrt (1 - δ)

end CriticalFK.F03
