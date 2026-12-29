import CriticalFK.S06DefsImages

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- U4.7-typical, p.51: length-typical anchor, both orientations, and one
majorant for every incident arc of relative mass at most delta. Uniform over
all qualifying bounded embeddings via ImageBound. theta>1/2 records the
arbitrarily high relative-length power when M increases.
from: P4_10, E4_1, U4_10_moments, U4_6_versions_repaired, L4.4, X-DMS-disk. -/
def U4_7_typical : Prop :=
  ∀ M > 0, ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) (1/4),
      ∃ T : RootedState → ℝ≥0∞, Measurable T ∧ ∀ s > 0,
        (∀ᵐ p ∂sampledRootLaw γ s, ∀ A : Set ℂ,
          IncidentArc p.1.2.2 p.2 δ A → ImageBound γ p.1.1 A (T p)) ∧
        ∀ t > 0, sampledRootLaw γ s {p | ENNReal.ofReal t < T p} ≤
          ENNReal.ofReal (C * t^(-M) * s^(beta γ * M) * δ^(alpha γ θ * M))

/-- U4.7-grid, p.51: a random length origin and a union bound cost one power
of delta, with one majorant for ALL short arcs. No independence of anchors.
from: U4_7_typical, L4.4, U4_7_grid_rotation. -/
def U4_7_grid : Prop :=
  ∀ M > 0, ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∃ T : ℝ → ℝ → DiskState → ℝ≥0∞,
      (∀ γ, Measurable (fun p : ℝ × DiskState => T γ p.1 p.2)) ∧
      ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) (1/8), ∀ s > 0,
        (∀ᵐ d ∂diskLaw γ s, ∀ A : Set ℂ,
          ShortArc d.2.2 δ A → ImageBound γ d.1 A (T γ δ d)) ∧
        ∀ t > 0, diskLaw γ s {d | ENNReal.ofReal t < T γ δ d} ≤
          ENNReal.ofReal (C * t^(-M) * s^(beta γ * M) * δ^(alpha γ θ * M - 1))

/-- The deterministic/measure-theoretic grid step is general for every diffuse
full-support circle measure. The origin wraps modulo one, including arcs crossing
it. from: rotation invariance of Lebesgue measure, inverse cumulative mass. -/
def U4_7_grid_rotation : Prop :=
  ∀ (ν : Measure ℂ) (s : ℝ), 0 < s → CircleLength ν s → ∀ N : ℕ, 8 ≤ N →
    (∀ j : Fin N,
      Measurable (fun u : ℝ => boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))) ∧
      (volume.restrict (Ico (0 : ℝ) 1)).map
        (fun u => boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))) = lengthProbability ν) ∧
    ∀ u : ℝ, ∀ A : Set ℂ, ShortArc ν (1 / (N : ℝ)) A → ∃ j : Fin N,
      let a := boundaryLabel ν (-1) (u + (j : ℕ) / (N : ℝ))
      let b := boundaryLabel ν (-1) (u + ((j : ℕ) + 2) / (N : ℝ))
      A ⊆ closure (initialArc a (turn a b)) ∧
        ν (closure (initialArc a (turn a b))) ≤ ENNReal.ofReal (2 * s / N)

/-- U4.7-whole, p.51: compatible networks for the whole boundary, including
both strip ends, with the perimeter scale s^beta and prescribed moment.
The same measurable H is used at EVERY positive perimeter, not an arbitrary
version of conditioning at a null perimeter event.
from: P4_10, E4_1, U4_6_versions_repaired, coarse central circuits. -/
def U4_7_whole : Prop :=
  ∀ M > 0, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∃ H : ℝ → DiskState → ℝ≥0∞,
      (∀ γ, Measurable (H γ)) ∧ ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s > 0,
        (∀ᵐ d ∂diskLaw γ s, ImageBound γ d.1 boundaryCircle (H γ d)) ∧
        moment (diskLaw γ s) (H γ) M ≤ ENNReal.ofReal (C * s^(beta γ * M))

/-- U4.7-images, p.51: one parent lower event controls a countable collection
of upper certificates. The factor 1/8 leaves room for two network branches and
interior endpoint approximations. This is a general deterministic/probability
lemma; neither independence nor a power rate for Euclidean diameter is assumed.
from: L4_9, U4_7_grid, U4_7_whole, L4.8 (closure maps). -/
def U4_7_images : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (U : Set ℂ)
    (D : Ω → ℂ → ℂ → ℝ≥0∞) (L : Ω → ℝ≥0∞)
    (A : ℕ → Ω → Set ℂ) (T : ℕ → Ω → ℝ≥0∞),
    (∀ᵐ ω ∂P, InteriorMetric U (D ω)) →
    (∀ i, Measurable (T i)) → ∀ ε > 0,
    LowerCertificate P D U (ε / 2) L →
    (∀ᵐ ω ∂P, ∀ i, NetworkBound U (D ω) (fun _ => 1) id (A i ω) (T i ω)) →
    ∀ t > 0,
      (∀ᵐ ω ∂P, (∃ i, ENNReal.ofReal ε ≤ Metric.ediam (A i ω)) →
        L ω ≤ ENNReal.ofReal t ∨ ∃ i, ENNReal.ofReal (t / 8) < T i ω) ∧
      P {ω | ∃ i, ENNReal.ofReal ε ≤ Metric.ediam (A i ω)} ≤
        P {ω | L ω ≤ ENNReal.ofReal t} +
          P {ω | ∃ i, ENNReal.ofReal (t / 8) < T i ω}

/-- U4.7-domain, p.51: the whole-domain Euclidean diameter is bounded by the
boundary diameter, without boundary injectivity. General holomorphic lemma.
from: two applications of the maximum principle. -/
def U4_7_domain : Prop :=
  ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
    ContinuousOn F (Metric.closedBall 0 1) →
    Metric.ediam (F '' Metric.closedBall 0 1) ≤ Metric.ediam (F '' Metric.sphere 0 1)

/-- U4.7-equicontinuity, p.51: actual standard child maps with compact positive
child and parent perimeters are equicontinuous in probability on the CLOSED disk.
The full marked-disk marginals include compactified boundary measures. No
noncollapse or boundary injectivity is concluded.
from: L4.4, L4_9, U4_7_grid, U4_7_images, U4_7_domain, L4.8,
diffuse-measure arc modulus and the Poisson-extension modulus. -/
def U4_7_equicontinuity : Prop :=
  ∀ {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    (c : ℕ → ChartCoupling E Ω) (γ p s : ℕ → ℝ),
    Tendsto γ atTop (𝓝 (2 : ℝ)) → (∀ j, γ j ∈ Ioc gamma0 (2 : ℝ)) →
    (∃ lo hi : ℝ, 0 < lo ∧ ∀ j, p j ∈ Icc lo hi ∧ s j ∈ Icc lo hi) →
    (∀ j, QualifiedEmbedding (γ j) (p j) (s j) (c j)) →
    ∀ ε > 0, ∀ η > 0, ∃ r > 0, ∃ N : ℕ, ∀ j ≥ N,
      ((c j).geometryLaw.prod (c j).fieldLaw)
        {ω | ∃ u ∈ Metric.closedBall (0 : ℂ) 1, ∃ v ∈ Metric.closedBall (0 : ℂ) 1,
          dist u v ≤ r ∧ ε < dist ((c j).closedMap ω u) ((c j).closedMap ω v)} < ENNReal.ofReal η
end CriticalFK.S06
