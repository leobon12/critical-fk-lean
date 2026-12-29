import CriticalFK.F02Definitions

/-! Logarithmic parametrizations of the four pieces of an annular sector.
This makes the truncated Hankel contour a rectangle in the logarithm plane.
No existence of a primitive or contour deformation is included in a definition.
-/

noncomputable section

open Complex

namespace CriticalFK.F02

/-- An outward radial segment; the parameter is logarithmic radius.
The multiplier `exp (x + θ I)` is the derivative of the parametrization. -/
def rayIntegral (f : ℂ → ℂ) (center : ℂ) (a b θ : ℝ) : ℂ :=
  ∫ x : ℝ in a..b, exp ((x : ℂ) + θ * I) *
    f (center + exp ((x : ℂ) + θ * I))

/-- A counterclockwise circular arc at logarithmic radius `a`. -/
def arcIntegral (f : ℂ → ℂ) (center : ℂ) (a u v : ℝ) : ℂ :=
  I * ∫ y : ℝ in u..v, exp ((a : ℂ) + y * I) *
    f (center + exp ((a : ℂ) + y * I))

/-- Positive orientation: lower ray outward, outer arc counterclockwise,
upper ray inward, inner arc clockwise. Arbitrary angles are allowed. -/
def sectorBoundaryIntegral (f : ℂ → ℂ) (center : ℂ) (a b u v : ℝ) : ℂ :=
  rayIntegral f center a b u - rayIntegral f center a b v +
    arcIntegral f center b u v - arcIntegral f center a u v

/-- The full positively oriented indented contour for coefficient extraction.
Its outer circle passes through `1 + a exp(iψ)`; the two rays have arguments
`ψ` and `2π - ψ` about 1. The small circle has radius `ρ`, and is traversed
clockwise along its long arc. Validity requires `0 < ρ < min a 1` and
`0 < ψ < π/2`, with the contour strictly inside the analytic domain. -/
def hankelContourIntegral (f : ℂ → ℂ) (n : ℕ) (a ρ ψ : ℝ) : ℂ :=
  let kernel : ℂ → ℂ := fun z => f z / z ^ (n + 1)
  let endpoint := 1 + (a : ℂ) * exp ((ψ : ℂ) * I)
  let φ := arg endpoint
  arcIntegral kernel 0 (Real.log ‖endpoint‖) φ (2 * Real.pi - φ) -
    rayIntegral kernel 1 (Real.log ρ) (Real.log a) (2 * Real.pi - ψ) -
    arcIntegral kernel 1 (Real.log ρ) ψ (2 * Real.pi - ψ) +
    rayIntegral kernel 1 (Real.log ρ) (Real.log a) ψ

end CriticalFK.F02
