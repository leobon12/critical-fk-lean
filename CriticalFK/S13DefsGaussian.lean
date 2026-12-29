import CriticalFK.S13DefsReference
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace CriticalFK.S13

/-- Ambient Gaussian evaluated on scaled affine coordinates. -/
def gaussian {d : ℕ} (mean : Fin d → ℝ) (σ : ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (-(∑ i, (x i - mean i) ^ 2) / (2 * σ ^ 2))

/-- A basis parametrizes the supplied affine lattice; no new lattice object.
Coordinate Lebesgue measure is Euclidean plane volume divided by the basis
covolume. This convention retains the covolume exactly, including rank zero. -/
def gaussianNormalizer {r d : ℕ}
    (basis : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (offset mean : Fin d → ℝ) (σ : ℝ) : ℝ :=
  ∫ t, gaussian mean σ (offset + basis t)

def affineGaussianSum {r d : ℕ}
    (basis : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (P : ℝ) (offset mean : Fin d → ℝ) (σ : ℝ) : ℝ :=
  P⁻¹ ^ r * ∑' k : Fin r → ℤ,
    gaussian mean σ (offset + basis (fun i => (k i : ℝ) / P))

def scaledAffineGaussian {r d : ℕ}
    (basis : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (P : ℝ) (offset mean : Fin d → ℝ) (σ : ℝ) : Measure (Fin d → ℝ) :=
  let point := fun k : Fin r → ℤ => offset + basis (fun i => (k i : ℝ) / P)
  (normalizeOr 0 (atomicLaw (fun k => ENNReal.ofReal (gaussian mean σ (point k))))).map point

def affineGaussianLimit {r d : ℕ}
    (basis : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (offset mean : Fin d → ℝ) (σ : ℝ) : Measure (Fin d → ℝ) :=
  (normalizeOr 0 (volume.withDensity
    (fun t => ENNReal.ofReal (gaussian mean σ (offset + basis t))))).map
      (fun t => offset + basis t)

example {d : ℕ} (m : Fin d → ℝ) (σ : ℝ) : gaussian m σ m = 1 := by
  simp [gaussian]

example {d : ℕ} (basis : (Fin 0 → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (P : ℝ) (a m : Fin d → ℝ) (σ : ℝ) :
    affineGaussianSum basis P a m σ = gaussian m σ a := by
  have h (v : Fin 0 → ℝ) : basis v = 0 := by
    rw [Subsingleton.elim v 0, map_zero]
  simp [affineGaussianSum, h]

end CriticalFK.S13
