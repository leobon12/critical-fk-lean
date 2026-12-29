import CriticalFK.S07DefsBranch
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Canonical signed Bessel driver: Brownian scale, inverse speed clock and
symmetric principal value. `limUnder` is total even on exceptional paths.
No continuity, existence of PV, or Loewner trace is postulated. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

abbrev BrownianPath := C(ℝ≥0, ℝ)

def besselDimension (κ : ℝ) : ℝ := 3 - 8 / κ

def speedClock (δ : ℝ) (B : BrownianPath) (s : ℝ≥0) : ℝ :=
  (2 - δ) ^ (-2 : ℤ) * ∫ u in (0 : ℝ)..s,
    Real.rpow |B (Real.toNNReal u)| (-2 * (1 - δ) / (2 - δ))

def inverseClock (δ : ℝ) (B : BrownianPath) (t : ℝ≥0) : ℝ≥0 :=
  (⨅ s : {s : ℝ≥0 // (t : ℝ) ≤ speedClock δ B s}, (s.val : ℝ≥0∞)).toNNReal

def signedBessel (δ : ℝ) (B : BrownianPath) (t : ℝ≥0) : ℝ :=
  let b := B (inverseClock δ B t)
  SignType.sign b * Real.rpow |b| (1 / (2 - δ))

/-- Cutoff is symmetric in the Brownian SCALE coordinate. -/
def pvTruncation (δ : ℝ) (B : BrownianPath) (s : ℝ≥0) (ε : ℝ) : ℝ :=
  (2 - δ) ^ (-2 : ℤ) * ∫ u in (0 : ℝ)..s,
    let b := B (Real.toNNReal u)
    if ε < |b| then (SignType.sign b : ℝ) *
      Real.rpow |b| (-(3 - 2 * δ) / (2 - δ)) else 0

def principalValue (δ : ℝ) (B : BrownianPath) (s : ℝ≥0) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (pvTruncation δ B s)

def forceDriver (κ : ℝ) (B : BrownianPath) (t : ℝ≥0) : ℝ :=
  -(2 / Real.sqrt κ) * principalValue (besselDimension κ) B
    (inverseClock (besselDimension κ) B t)

def branchDriver (κ : ℝ) (B : BrownianPath) (t : ℝ≥0) : ℝ :=
  forceDriver κ B t + Real.sqrt κ * signedBessel (besselDimension κ) B t

/-- The raw pair (O,W), not the Cauchy boundary-length pair. -/
def criticalDriverLaw : Measure ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)) :=
  MoT.Lev.wiener.map (fun B => (forceDriver 4 B, branchDriver 4 B))

/-- Locally uniform convergence with a common real-time parameter. -/
def LocallyUniform {E : Type} [PseudoMetricSpace E]
    (f : ℕ → ℝ≥0 → E) (g : ℝ≥0 → E) : Prop :=
  ∀ H ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ t ≤ H, dist (f n t) (g t) < ε

/-- Excursions retain endpoints and signs. Uniform convergence alone does not
imply this condition. Components of the nonzero set are encoded as intervals. -/
def IsExcursion (X : ℝ≥0 → ℝ) (a b : ℝ≥0) : Prop :=
  a < b ∧ X a = 0 ∧ X b = 0 ∧ ∀ t ∈ Ioo a b, X t ≠ 0

def ExcursionsMatch (X : ℕ → ℝ≥0 → ℝ) (Y : ℝ≥0 → ℝ) : Prop :=
  ∀ a b, IsExcursion Y a b → ∃ an bn : ℕ → ℝ≥0,
    Tendsto an atTop (𝓝 a) ∧ Tendsto bn atTop (𝓝 b) ∧
    ∀ᶠ n in atTop, IsExcursion (X n) (an n) (bn n) ∧
      SignType.sign (X n ((an n + bn n) / 2)) = SignType.sign (Y ((a + b) / 2))

example : besselDimension 4 = 1 := by norm_num [besselDimension]
example (B : BrownianPath) : speedClock 1 B 0 = 0 := by simp [speedClock]
example (B : BrownianPath) (ε : ℝ) : pvTruncation 1 B 0 ε = 0 := by simp [pvTruncation]

end CriticalFK.S07
