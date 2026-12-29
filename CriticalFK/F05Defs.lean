import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Objects for F05. Frequencies use `exp(i u x)`, without a `2*pi` in the exponent.
`paperPerimeter` is indexed by map area, whereas `peelingTime` is indexed by perimeter.
No local limit or Fourier estimate is built into these definitions. -/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F05

def atom (p : PMF ℤ) (k : ℤ) : ℝ := (p k).toReal

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

def characteristic (p : PMF ℤ) (u : ℝ) : ℂ :=
  ∑' k : ℤ, (atom p k : ℂ) * phase (u * k)

def OnLattice (p : PMF ℤ) (b d : ℤ) : Prop :=
  ∀ k, p k ≠ 0 → ∃ z : ℤ, k = b + d * z

/-- The span is maximal among integer lattice cosets containing the support.
For an integer-valued nondegenerate law this is its usual maximal lattice span. -/
def MaximalSpan (p : PMF ℤ) (b d : ℤ) : Prop :=
  0 < d ∧ OnLattice p b d ∧
    ∀ b' d' : ℤ, 0 < d' → OnLattice p b' d' → d' ≤ d

def window (a : ℝ) (d : ℤ) : Set ℝ :=
  Icc (-(Real.pi * a / d)) (Real.pi * a / d)

def truncatedCharacteristic (p : PMF ℤ) (a : ℝ) (d : ℤ) : ℝ → ℂ :=
  (window a d).indicator (fun u => characteristic p (u / a))

def inverseFourier (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ u : ℝ, phase (-u * x) * f u

/-- Epsilon formulation avoids the junk value of the supremum of an unbounded set. -/
def UniformLocalLimit (p : ℕ → PMF ℤ) (a : ℕ → ℝ) (b : ℕ → ℤ)
    (d : ℤ) (g : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ k : ℤ,
    (∃ z : ℤ, k = b n + d * z) →
      |a n / d * atom (p n) k - g ((k : ℝ) / a n)| < ε

/-- Law of the sum of `n` independent increments with law `p`, starting at zero. -/
def walkLaw (p : PMF ℤ) : ℕ → PMF ℤ
  | 0 => PMF.pure 0
  | n + 1 => (walkLaw p n).bind (fun x => p.map (fun y => x + y))

def cauchyDensity (s x : ℝ) : ℝ := s / (Real.pi * (s ^ 2 + x ^ 2))

/-- Uncentered attraction to the centered Cauchy law of scale `s`. -/
def CauchyAttraction (p : PMF ℤ) (a : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ u : ℝ, Tendsto (fun n => characteristic p (u / a n) ^ n) atTop
    (𝓝 (Complex.exp (-(s * |u|) : ℂ)))

def paperPerimeter (n : ℕ) : ℝ :=
  (2 / Real.pi) * Real.sqrt n * Real.log n

def peelingTime (P : ℝ) : ℝ := (Real.pi ^ 2 / 2) * P / Real.log P

def volumeScale (p : ℕ) : ℝ := Real.log p ^ 2 / (p : ℝ) ^ 2

def volumeDensity (x : ℝ) : ℝ :=
  if 0 < x then (Real.pi ^ 2 / 8) / x ^ 2 * Real.exp (-(Real.pi ^ 2 / 8) / x)
  else 0

def bridgeAtom (p : PMF ℤ) (m n : ℕ) (k z : ℤ) : ℝ :=
  atom (walkLaw p m) z * atom (walkLaw p (n - m)) (k - z) /
    atom (walkLaw p n) k

end CriticalFK.F05
