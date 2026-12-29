import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! S16-owned distortion objects, p. 149. All definitions are total. Extrema
and the limiting eccentricity take values in the complete lattice [0,∞]. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.S16

/-- Maximum image radius on a circle; zero for the empty circle. -/
def outerRadius (f : ℂ → ℂ) (x : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨆ y : Metric.sphere x r, ENNReal.ofReal (dist (f y) (f x))

/-- Minimum image radius on a circle; infinity for the empty circle. -/
def innerRadius (f : ℂ → ℂ) (x : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ⨅ y : Metric.sphere x r, ENNReal.ofReal (dist (f y) (f x))

/-- This is a single planar chart formula. At infinity choose a target chart
before applying it. Zero denominators retain ENNReal's explicit conventions. -/
def quarterEccentricity (f : ℂ → ℂ) (x : ℂ) : ℝ≥0∞ :=
  Filter.limsup (fun r : ℝ => outerRadius f x (r / 4) / innerRadius f x r)
    (𝓝[>] (0 : ℝ))

/-- The matrix of a real differential in the oriented basis (1,i). -/
def differentialMatrix (A : ℂ →L[ℝ] ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(A 1).re, (A Complex.I).re; (A 1).im, (A Complex.I).im]

/-- AᵀA/|det A|. Singular A has value zero, not an assumed inverse. -/
def distortionTensor (A : ℂ →L[ℝ] ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  |(differentialMatrix A).det|⁻¹ •
    ((differentialMatrix A).transpose * differentialMatrix A)

def fieldDistortion (f : ℂ → ℂ) (x : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  distortionTensor (fderiv ℝ f x)

/-- Three independent entries, bounded injectively without losing signs. -/
def tensorCode (T : Matrix (Fin 2) (Fin 2) ℝ) : Fin 3 → ℝ :=
  fun i => let a := (![T 0 0, T 1 1, T 0 1] : Fin 3 → ℝ) i
           a / (1 + |a|)

def quarterTurn : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- The geometric bound used before taking the limsup. -/
def HasQuarterBound (f : ℂ → ℂ) (U : Set ℂ) (K : ℝ≥0∞) : Prop :=
  ∀ x ∈ U, ∃ δ > (0 : ℝ), ∀ r, 0 < r → r < δ →
    outerRadius f x (r / 4) ≤ K * innerRadius f x r

example : differentialMatrix (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [differentialMatrix]

example : distortionTensor (0 : ℂ →L[ℝ] ℂ) = 0 := by
  simp [distortionTensor, differentialMatrix]

example : tensorCode (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
  ext i
  fin_cases i <;> simp [tensorCode]

end CriticalFK.S16
