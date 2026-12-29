import CriticalFK.S10DefsEnergy
import CriticalFK.P07Definitions

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal
namespace CriticalFK.S10

/-- E6.3, p. 97. Separated fixed-width DIRICHLET strip bands have a joint
density with second moment exp(C m exp(-2g)). Constants precede m and every
band position; a sufficiently large gap is essential. P07 supplies the
definitions, not an assumed theorem. from: none. -/
def E6_3 : Prop := ∀ w : ℝ, 0 < w →
  ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℝ, 0 < g₀ ∧
    ∀ m : ℕ, 1 ≤ m → ∀ g : ℝ, g₀ ≤ g → ∀ a : Fin m → ℝ,
      P07.SeparatedBands w g a →
      ∃ q : ((i : Fin m) → Fld (P07.band w (a i))) → ℝ≥0∞,
        Measurable q ∧ P07.jointLaw w a = (P07.productLaw w a).withDensity q ∧
        (∫⁻ x, q x ^ 2 ∂P07.productLaw w a) ≤
          ENNReal.ofReal (Real.exp (C * (m : ℝ) * Real.exp (-2 * g)))

/-- U6.2e, pp. 97–98. Boundary-tent contacts have exponential tails uniformly
over center, scale, and relative scale. Closure contacts are included.
from: L6.5, U6.1g, E6.3; X-WW-Level. -/
def U6_2e : Prop := ∀ width depth : ℝ, 0 < width → 0 < depth →
  ∃ A d t₀ : ℝ, 0 < A ∧ 0 < d ∧ 0 < t₀ ∧
    ∀ c : ℝ, ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ t₀ → ∀ j : ℕ,
      (gffLaw dWin (fun _ => c * heightGap))
        {h | LongTentContact width depth ζ t j c h} ≤
          ENNReal.ofReal (A * Real.exp (-d * j))

/-- E6.2, pp. 97–98. One deterministic constant controls every deterministic
Jordan conformal map by its IMAGE AREA. The map is fixed before the half-layer;
r=0 is excluded. from: U6.2e, L6.5. Repair: no uniform boundary modulus is assumed. -/
def E6_2 : Prop := ∃ A : ℝ, 0 < A ∧
  ∀ (U : Window) (f : ℂ → ℂ), JordanConformalMap f U →
    imageEnergy f = volume (points U) ∧
    ∀ c r : ℝ, 0 < r →
      (gffLaw dWin (fun _ => c * heightGap)) {h | LargeCell f r c h} ≤
        min 1 (ENNReal.ofReal A * volume (points U) / ENNReal.ofReal (r ^ 2))

/-- Conditional E6.2: integrate charts chosen before the fresh field. This
states the conditional uniformity actually needed when summing over callers.
from: E6.2 (Tonelli/disintegration). -/
def E6_2_conditional : Prop := ∃ A : ℝ, 0 < A ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω), IsProbabilityMeasure P →
    ∀ (U : Ω → Window) (f : Ω → ℂ → ℂ),
      Measurable U → Measurable (fun p : Ω × ℂ => f p.1 p.2) →
      (∀ ω, JordanConformalMap (f ω) (U ω)) →
      ∀ c r : ℝ, 0 < r → ∀ E : Set Ω, MeasurableSet E →
        (P.prod (gffLaw dWin (fun _ => c * heightGap)))
          {x | x.1 ∈ E ∧ LargeCell (f x.1) r c x.2} ≤
            ∫⁻ ω in E, min 1 (ENNReal.ofReal A * volume (points (U ω)) /
              ENNReal.ofReal (r ^ 2)) ∂P

/-- U6.2f, p. 98. Under the ordinary Dirichlet law the exact expected active
EUCLIDEAN area after k pairs is 2^-k times the initial area. A fixed point
terminates almost surely; this does not say every point terminates on one event.
from: D6.6, U6.2a; X-ASW-BTLS. -/
def U6_2f : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  (∀ n : ℕ, MeasurableSet {x : Fld U × ℂ | x.2 ∈ activeAreaSet U c x.1 n}) ∧
  (∀ k : ℕ,
    (∫⁻ h, volume (activeAreaSet U c h (2 * k)) ∂gffLaw U (fun _ => c * heightGap)) =
      (1 / 2 : ℝ≥0∞) ^ k * volume (points U)) ∧
  (∀ n : ℕ,
    (∫⁻ h, volume (activeAreaSet U c h n) ∂gffLaw U (fun _ => c * heightGap)) ≤
      (1 / 2 : ℝ≥0∞) ^ (n / 2) * volume (points U)) ∧
  (∀ z ∈ points U, ∀ k : ℕ,
    (gffLaw U (fun _ => c * heightGap)) {h | z ∈ activeAreaSet U c h (2 * k)} =
      (1 / 2 : ℝ≥0∞) ^ k) ∧
  ∀ z : ℕ → ℂ, (∀ i, z i ∈ points U) →
    ∀ᵐ h ∂gffLaw U (fun _ => c * heightGap), ∀ i,
      ∃ N : ℕ, ∀ n ≥ N, z i ∉ activeAreaSet U c h n

/-- L6.8 geometric assembly step. Absolute continuity transfers these sample
properties, not the unbiased expectation in U6.2f.
from: L6.5, D6.6, E6.2, E6.2_conditional, U6.2f (Borel–Cantelli). -/
def L6_8_mesh : Prop := ∀ U : Window, IsJordanWindow U → ∀ c : ℝ,
  ∀ μ : Measure (Fld U), μ ≪ gffLaw U (fun _ => c * heightGap) →
    ∀ᵐ h ∂μ, UniformActiveMesh U c h ∧ StageNullFamily U c h ∧ ReachesOriginalChildren U c h

/-- L6.8, pp. 97–98. Uniform tent tails, conformal-energy control, and
uniformly shrinking active canonical domains; every original child is reached.
from: U6.2e, E6.2, L6_8_mesh. -/
def L6_8 : Prop := U6_2e ∧ E6_2 ∧ L6_8_mesh

end CriticalFK.S10
