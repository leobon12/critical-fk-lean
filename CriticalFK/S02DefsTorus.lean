import CriticalFK.S02DefsSigned
import CriticalFK.P05Torus
import LQGMetric.Papers.DGo.CouplingTail

/-! A concrete spectral normalization of the mean-zero unit-flat-torus GFF
circle process. Fourier covariance has coefficient 1/(2π|k|²), hence logarithmic
singularity log(1/|z-w|). No maximum estimate is part of its definition. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

abbrev TorusCircleSample := ℝ → ℂ → ℝ

def fourierFrequency (k : ℤ × ℤ) (z : ℂ) : ℝ :=
  (k.1 : ℝ) * z.re + (k.2 : ℝ) * z.im

def circleMultiplier (ε : ℝ) (k : ℤ × ℤ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in Icc (0 : ℝ) (2 * Real.pi),
    Real.cos (2 * Real.pi * ε *
      ((k.1 : ℝ) * Real.cos θ + (k.2 : ℝ) * Real.sin θ))

def torusCircleCovariance (ε δ : ℝ) (z w : ℂ) : ℝ :=
  ∑' k : ℤ × ℤ, if k = (0, 0) then 0 else
    circleMultiplier ε k * circleMultiplier δ k *
      Real.cos (2 * Real.pi * fourierFrequency k (z - w)) /
        (2 * Real.pi * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2))

/-- Positive radii, centered joint Gaussian finite-dimensional distributions,
spatial continuity, and exact periodicity. All are properties to be proved of
the total selected law, not assumptions used to construct a ProbabilityMeasure. -/
def TorusCircleSpecification (P : Measure TorusCircleSample) : Prop :=
  IsProbabilityMeasure P ∧
  IsGaussianProcess (fun i : Ioi (0 : ℝ) × ℂ => fun X : TorusCircleSample => X i.1 i.2) P ∧
  (∀ ε > 0, ∀ z, ∫ X, X ε z ∂P = 0) ∧
  (∀ ε > 0, ∀ δ > 0, ∀ z w,
    cov[fun X => X ε z, fun X => X δ w; P] = torusCircleCovariance ε δ z w) ∧
  ∀ᵐ X ∂P, ∀ ε > 0, Continuous (X ε) ∧
    ∀ z : ℂ, ∀ k : ℤ × ℤ, X ε (z + (k.1 : ℂ) + (k.2 : ℂ) * Complex.I) = X ε z

def torusCircleLaw : Measure TorusCircleSample := Classical.epsilon TorusCircleSpecification

/-- Bounded normalization uses the WHOLE torus, preserving stationarity. -/
def normalizedVariation (μ : Measure P05.Torus) : Measure P05.Torus :=
  (1 + μ univ)⁻¹ • μ

theorem fourierFrequency_zero (z : ℂ) : fourierFrequency (0, 0) z = 0 := by
  simp [fourierFrequency]

theorem normalizedVariation_zero : normalizedVariation 0 = 0 := by
  simp [normalizedVariation]

end CriticalFK.S02
