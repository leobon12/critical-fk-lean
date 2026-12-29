import CriticalFK.S06DefsEstimates

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- U4.10-walk, p.50: a killed variance-two centered Gaussian walk spends
exponentially few visits in a band, on the square-bandwidth scale, UNIFORMLY
in its starting height. General walk lemma, not a disk-law assertion.
from: independent Gaussian increments, stopping-block argument. -/
def U4_10_walk : Prop :=
  ∀ B > 0, ∃ c > 0, ∃ C > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (G : ℕ → Ω → ℝ), (∀ n, Measurable (G n)) → iIndepFun G P →
      (∀ n, P.map (G n) = gaussianReal 0 2) →
      ∀ w ≥ 0, ∀ J ≥ 0, ∀ k : ℕ,
        P {ω | (k : ℝ≥0∞) ≤ killedVisits G w B J ω} ≤
          ENNReal.ofReal (C * Real.exp (-c * k / (J + 1)^2))

/-- U4.10-visits, p.50: simultaneous polynomial visit bound for EVERY spatial
boundary chain on one measurable event. from: L4.3, U4_10_grid,
U4_10_walk, U4_10_series, first-excess endpoint transfer. -/
def U4_10_visits : Prop :=
  ∃ A > 0, ∃ C > 0, ∃ b ≥ 0, ∀ y ≥ 1, ∃ G : Set PlaneField,
    MeasurableSet G ∧ pinnedLaw Gᶜ ≤ ENNReal.ofReal (C * (1 + y)^b * Real.exp (-y)) ∧
    G ⊆ barrier y ∧ ∀ h ∈ G, ∀ x ∈ testInterval, ∀ J : ℕ, 1 ≤ J →
      visitCount h x y J ≤ ENNReal.ofReal (A * ((J : ℝ) + 1)^4)

/-- U4.10-series, p.50: the logarithmically weighted ballot series is summable
with the stated polynomial dependence on the barrier. Strict b>2/3 is essential.
from: real p-series and logarithm-versus-power estimates. -/
def U4_10_series : Prop :=
  ∀ b > (2/3 : ℝ), ∀ c ≥ 0, ∃ C > 0, ∀ y ≥ 1,
    Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-3*b/2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-3*b/2) *
      (1 + y + Real.log (2 + ((n : ℝ) + 1))) ^ c) ≤ C * (1 + y)^c

/-- U4.10-slab, pp.50–51: the countable majorant controls compatible all-point
networks, has the exponential-in-barrier tail, and moments qd<1. For the
transferred lateral law we retain qd<1/4 to pay the Holder losses; the paper's
unqualified retention of the sharp threshold is repaired explicitly.
from: U4_10_grid, U4_10_visits, U4_10_series, U4_10_ratio,
forced-intersection and finite-prefix network construction. -/
def U4_10_slab : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∃ b ≥ 0,
    (∀ γ ∈ Ioc γ₀ (2 : ℝ),
      let A := fun h => 10 * slabMajorant γ θ (modelProxy γ h) (modelBoundary γ h)
      AEMeasurable A pinnedLaw ∧
      (∀ᵐ h ∂pinnedLaw, SlabAccess γ θ (modelProxy γ h) (modelBoundary γ h) (A h)) ∧
      (∀ y ≥ 1, pinnedLaw {h | ENNReal.ofReal (C * Real.exp (deficit θ * y)) < A h} ≤
        ENNReal.ofReal (C * (1 + y)^b * Real.exp (-y)))) ∧
    (∀ q > 0, q * deficit θ < 1 → ∃ Cq > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ),
      moment pinnedLaw (fun h => slabMajorant γ θ (modelProxy γ h) (modelBoundary γ h)) q ≤
        ENNReal.ofReal Cq) ∧
    ∀ q > 0, q * deficit θ < 1/4 → ∃ Cq > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ k : ℤ,
      AEMeasurable (fun h => lateralCoefficient γ θ h k) (gaussField hWin latH) ∧
      moment (gaussField hWin latH) (fun h => lateralCoefficient γ θ h k) q ≤ ENNReal.ofReal Cq

/-- U4.10-radial, p.51: restoring radius and perimeter gives the inverse total
mass exponent -(1-theta)*beta, with the actual convergent unit conversion.
The ratio here divides by absolute interval mass^alpha; multiplying by the
one-sided tail^alpha gives precisely the display in the paper.
The perimeter may be any measurable positive function of the sample (constants included); the
exceptional null set may depend on this function, not on the slab k. One null set for all
uncountably many constants s cannot be had for a selected local metric.
from: U4_10_slab, U4_6_versions_repaired, L4.1, L4.4, displaced interval inclusion. -/
def U4_10_radial : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ),
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s : StripNoise → ℝ, Measurable s → (∀ ω, 0 < s ω) →
      ∀ᵐ ω ∂stripNoiseLaw, ∀ k : ℤ,
      diskSlabRatio γ θ (s ω) ω k ≤
        ENNReal.ofReal (s ω ^ (beta γ - alpha γ θ) * boundaryScale γ ^ (-beta γ)) *
          shapePerimeter γ ω ^ (-(1 - θ) * beta γ) * lateralCoefficient γ θ ω.2 k *
          radialFactor (drift γ) (deficit θ) 10 4 ω.1 k

/-- U4.10-occupation, p.51: all occupation moments, uniformly INCLUDING zero
drift; inverse normalizer moments and two-sided tilt-denominator bounds are
under the UNTILTED reference law. from: E2.4, three-dimensional Gaussian
transition-density grouping, L4.1, L4.4. Marginal one-window moments alone
are not sufficient for this assertion. -/
def U4_10_occupation : Prop :=
  (∀ d > 0, ∀ C > 0, ∀ R > 0, ∀ a₀ ≥ 0, ∀ p > 0, ∃ B > 0,
    ∀ a ∈ Icc (0 : ℝ) a₀,
      AEMeasurable (fun w => ∑' k : ℤ, radialFactor a d C R w k) twoSided ∧
      moment twoSided (fun w => ∑' k : ℤ, radialFactor a d C R w k) p ≤ ENNReal.ofReal B) ∧
  (∀ q > 0, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ B > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ),
    moment stripNoiseLaw (shapePerimeter γ) (-q) ≤ ENNReal.ofReal B) ∧
  ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ c > 0, ∃ C > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ),
    ENNReal.ofReal c ≤ moment stripNoiseLaw (shapePerimeter γ) (exponent γ) ∧
    moment stripNoiseLaw (shapePerimeter γ) (exponent γ) ≤ ENNReal.ofReal C

/-- General product-law version used after occupation: lateral coefficients
can be arbitrarily dependent across slabs. The only independence is the product
between the entire coefficient sequence and the radial path.
from: U4_10_occupation, conditional Minkowski. -/
def U4_10_occupation_weighted : Prop :=
  ∀ d > 0, ∀ C > 0, ∀ R > 0, ∀ a₀ ≥ 0, ∀ p ≥ 1, ∃ B > 0,
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A : ℤ → Ω → ℝ≥0∞), (∀ k, AEMeasurable (A k) μ) →
      (∀ k, moment μ (A k) p ≤ 1) → ∀ a ∈ Icc (0 : ℝ) a₀,
      moment (μ.prod twoSided)
        (fun ω => ∑' k : ℤ, A k ω.1 * radialFactor a d C R ω.2 k) p ≤ ENNReal.ofReal B
end CriticalFK.S06
