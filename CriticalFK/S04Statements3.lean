import CriticalFK.S04Statements2

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc PositiveQMetric
open scoped ENNReal Classical RealInnerProductSpace

namespace CriticalFK.S04

/-- U4.2-ballot general packet, p.36. This is a general Gaussian walk
estimate, retaining P06's bounded independent Gaussian initial coordinate.
The bound also allows real band offsets. from: Gaussian bridge interpolation. -/
def BallotGeneral : Prop :=
  ∀ B : ℝ, 0 ≤ B → ∃ C : ℝ, 0 < C ∧
    ∀ (d : ℕ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : WhiteNoiseIndex d → Ω → ℝ), IsWhiteNoise P W →
      ∀ (s : ℕ → WhiteNoiseIndex d) (f : WhiteNoiseIndex d), ‖f‖ ≤ B →
      ∀ n : ℕ, 1 ≤ n → SubcriticalLimit.Mx.IsWalk s n →
      (∀ i ≤ n, ⟪s i, f⟫ = 0) → ∀ y : ℝ, 0 ≤ y → ∀ j : ℝ,
        (CriticalFK.P06.endpointTilt P W s f n)
          (CriticalFK.P06.ballotEvent
            (fun i ω => 2 * (i : ℝ) - W (CriticalFK.P06.semicircleVector s f i) ω) n y j)
          ≤ ENNReal.ofReal (C * (1+y+|j|+Real.log (2+(n:ℝ))) ^ 3 /
            ((n:ℝ) * Real.sqrt n))

/-- U4.2-ballot, p.36: separate endpoint tilts give a survival/band bound
of order n^-3/2 with a polynomial buffer. Pin is the enclosing semicircle.
from: BallotGeneral; reflected logarithmic covariance calculation.
Repair: discrete survival requires a Brownian-bridge buffer. -/
def U4_2_ballot : Prop := BallotGeneral ∧
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ x ∈ enlargedInterval, IsProbabilityMeasure (gaussianTilt 1 n x) ∧
    ∀ y : ℝ, 0 ≤ y → ∀ j : ℤ,
      (gaussianTilt 1 n x)
        (CriticalFK.P06.ballotEvent
          (fun i h => 2 * (i : ℝ) - semicircleAverage h i x) n y j)
        ≤ ENNReal.ofReal (C * (1+y+|(j:ℝ)|+Real.log (2+(n:ℝ))) ^ m * (n:ℝ) ^ (-(3/2:ℝ)))

/-- U4.2-oscillation, p.36: spatial semicircle oscillations have uniform
Gaussian tails under both the original and the endpoint-tilted laws.
from: X-DS-GMC, reflected covariance increment estimate, Gaussian chaining.
Repair: bounded pointwise variances alone are not a supremum bound.
The event is a supremum over an uncountable interval of raw limits, hence only
null measurable. -/
def U4_2_oscillation : Prop :=
  (∀ᵐ h ∂pinnedLaw, Continuous (fun p : ℝ × ℝ => semicircleAverage h p.1 p.2)) ∧
  ∀ A : ℝ, 0 < A → ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧
    (∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ u : ℝ, 0 ≤ u →
      NullMeasurableSet {h | u < oscillation A n x h} pinnedLaw ∧
      pinnedLaw {h | u < oscillation A n x h} ≤ ENNReal.ofReal (C * Real.exp (-c*u^2)) ∧
      gaussianTilt 1 n x {h | u < oscillation A n x h} ≤ ENNReal.ofReal (C * Real.exp (-c*u^2))) ∧
    ∀ n : ℕ, ∀ x ∈ enlargedInterval, ∀ s t : ℝ, |s| ≤ A → |t| ≤ A →
      (x + Real.exp (-(n:ℝ))*s) ∈ enlargedInterval →
      (x + Real.exp (-(n:ℝ))*t) ∈ enlargedInterval →
      ∫ h, (semicircleAverage h n (x + Real.exp (-(n:ℝ))*s) -
        semicircleAverage h n (x + Real.exp (-(n:ℝ))*t)) ^ 2 ∂pinnedLaw ≤ C * |s-t| ^ η

/-- L4.3 barrier packet, pp.36–37: simultaneous over all centers and all
integer scales, for the fixed radius-four pin. from: U4.2-ballot,
U4.2-oscillation. The first failing scale is global over the enlarged interval.
`barrier y` is an uncountable intersection, hence only null measurable. -/
def L4_3_barrier : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ y : ℝ, 0 ≤ y →
    NullMeasurableSet (barrier y) pinnedLaw ∧
    pinnedLaw (barrier y)ᶜ ≤ ENNReal.ofReal (C * (1+y)^m * Real.exp (-y))

/-- L4.3, pp.36–37, including its printed sentence about the ballot and
oscillation bounds. from: U4.2-ballot, U4.2-oscillation, L4_3_barrier. -/
def L4_3 : Prop := L4_3_barrier ∧ U4_2_ballot ∧ U4_2_oscillation

/-- U4.2-whitney, p.37: barrier-restricted cell moments are summable,
there is no free-edge concentration, and a closed slab has a small moment.
Dyadic Whitney cells replace the equivalent exp(n) mesh. The n^-3b/2
power and the required positive gap γ₀p>1 are retained.
from: L4.2, L4.3, U4.2-ballot, X-DS-GMC.
Repair: enlarge the GLOBAL barrier to centerwise COARSE survival before
integrating the independent fine Dirichlet mass; no conditional independence
of the fine field given the global barrier is asserted. -/
def U4_2_whitney : Prop :=
  ∃ p γ₀ : ℝ, p ∈ Ioo (1/2:ℝ) 1 ∧ Subcritical γ₀ ∧ 1 < γ₀*p ∧
    (∀ b ∈ Ioo (2/3:ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n → 1 ≤ n → ∀ γ ∈ Ioo γ₀ 2, ∀ y : ℝ, 0 ≤ y →
        ∫⁻ h in barrier y,
          ∑ i ∈ Finset.range (2 ^ n), (halfAreaBelow γ h (whitneyCell n i)) ^ p ∂pinnedLaw
        ≤ ENNReal.ofReal (C * Real.exp ((γ*p-1)*y) *
          (1+y+Real.log (2+(n:ℝ))) ^ m * (n:ℝ) ^ (-(3*b/2)))) ∧
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ γ ∈ Ioo γ₀ 2,
        pinnedLaw {h | ENNReal.ofReal ε < halfAreaBelow γ h (boundaryLayer n)} ≤ ENNReal.ofReal δ) ∧
    (∃ q : ℝ, 0 < q ∧ ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2,
      ∫⁻ h, halfAreaBelow γ h (slab (-1/2) (1/2)) ^ q ∂pinnedLaw ≤ C) ∧
    ∀ A : PlaneField → Measure ℂ, Measurable A →
      (∀ᵐ h ∂pinnedLaw, IsFiniteMeasure (A h) ∧ A h (slab (-1/2) (1/2))ᶜ = 0) →
      MeasureProbability pinnedLaw (𝓝[<] (2:ℝ))
        (fun γ h => (halfAreaBelow γ h).restrict (slab (-1/2) (1/2))) A →
      ∀ᵐ h ∂pinnedLaw, A h {z | z.im = 0} = 0

/-- U4.2-radial-tail, p.37: the variance-two radial deficit has summable
unit-window exponential moments, on both independent half-lines, uniformly
for bounded drifts and positive compact ranges of b.
from: E2.4, L2.5; three-dimensional Gaussian density and increment bound. -/
def U4_2_radial_tail : Prop :=
  ∀ a₀ b₀ b₁ : ℝ, 0 ≤ a₀ → 0 < b₀ → b₀ ≤ b₁ →
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Icc (0:ℝ) a₀, ∀ b ∈ Icc b₀ b₁,
      ∀ k : ℤ, (1 ≤ k ∨ k ≤ -2) →
        ∫⁻ w, ENNReal.ofReal (Real.exp (-b * radialMinimum a w k)) ∂twoSided ≤
          ENNReal.ofReal (C * (min |(k:ℝ)| |(k:ℝ)+1|) ^ (-(3/2:ℝ)))

end CriticalFK.S04
