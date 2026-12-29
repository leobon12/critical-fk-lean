import CriticalFK.S06DefsCertificates

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- L4.9, pp.48–49: all macroscopic interior parent paths have a positive
measurable lower certificate, uniformly in near-critical gamma and compact
positive parent perimeters. A boundary collar argument is required; local
metric positivity alone is insufficient. from: D4_6_proxy_repaired, U4_6_costs, L4.1, L4.4. -/
def L4_9 : Prop :=
  ∀ slo shi : ℝ, 0 < slo → slo ≤ shi → ∀ ε > 0,
    ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ L : ℝ → ℝ → StripNoise → ℝ≥0∞,
      (∀ γ ∈ Ioc γ₀ (2 : ℝ),
        Measurable (fun p : ℝ × StripNoise => L γ p.1 p.2) ∧ ∀ s ∈ Icc slo shi,
        LowerCertificate (shapeLaw γ) (fun ω => unitProxy γ (diskField γ s ω))
          (points dWin) ε (L γ s)) ∧
      ∀ η > 0, ∃ ℓ > 0, ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s ∈ Icc slo shi,
        shapeLaw γ {ω | L γ s ω < ENNReal.ofReal ℓ} < ENNReal.ofReal η

/-- P4.10, pp.49–51: for each requested moment, choose theta FIRST and then
a near-critical interval. One perimeter-independent measurable constant controls
all points, both sides and both ends, via common-root finite networks.
The perimeter may be any measurable positive function of the sample, constants included; the
exceptional null set may depend on this function (the selected local metric and the selected
critical boundary measure are right only almost surely for each law, so one null set for
all uncountably many s cannot be had). K does not depend on s.
from: E4_1, U4_10_moments (which in turn use ratio/grid/visits/slab/radial/occupation). -/
def P4_10 : Prop :=
  ∀ M > 0, ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∃ K : ℝ → StripNoise → ℝ≥0∞,
      (∀ γ ∈ Ioc γ₀ (2 : ℝ), Measurable (K γ) ∧
        moment (shapeLaw γ) (K γ) M ≤ ENNReal.ofReal C) ∧
      ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s : StripNoise → ℝ, Measurable s → (∀ ω, 0 < s ω) →
        ∀ᵐ ω ∂shapeLaw γ, AccessBoundLocal γ θ (s ω) (diskField γ (s ω) ω)
          (stripLength γ (diskField γ (s ω) ω)) (K γ ω)

/-- E4.1, p.49: the constructed access coefficient gives exactly
K s^(2xi0/gamma) (one-sided tail/s)^(theta*2xi0/gamma), with arbitrarily
small endpoint neighborhoods and common approach points. from: U4_10_slab,
U4_10_radial, U4_6_weight, U4_6_versions_repaired, deterministic Whitney network lemma.
This is the explicit construction behind the display; no moment is assumed.
Quantifiers over the perimeter as in P4_10. -/
def E4_1 : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ),
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s : StripNoise → ℝ, Measurable s → (∀ ω, 0 < s ω) →
      ∀ᵐ ω ∂shapeLaw γ, AccessBoundLocal γ θ (s ω) (diskField γ (s ω) ω)
        (stripLength γ (diskField γ (s ω) ω)) (accessConstant γ θ ω)

/-- U4.10-moments, p.49: the SAME explicit constant as E4.1 has the requested
moment, under the normalized DMS tilt (at gamma=2 the tilt is one).
Changing M may change theta. from: U4_10_slab, U4_10_radial,
U4_10_occupation, L4.1, L4.4. -/
def U4_10_moments : Prop :=
  ∀ M > 0, ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∀ γ ∈ Ioc γ₀ (2 : ℝ),
      Measurable (accessVersion γ θ) ∧
      accessVersion γ θ =ᵐ[shapeLaw γ] accessConstant γ θ ∧
      moment (shapeLaw γ) (accessVersion γ θ) M ≤ ENNReal.ofReal C

/-- U4.10-ratio, pp.49–50: displaced interval masses and actual Whitney
circuit/bridge costs have the exact residual exponential and uniform endpoint-
tilted moments. The fixed four-level offset is absorbed into the coarse links.
from: L4.1, U4_6_costs, U4_6_weight. -/
def U4_10_ratio : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ p > 0, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ n : ℕ, ∀ x ∈ enlargedInterval,
      AEMeasurable (fun h => residual γ θ h n x) (gaussianTilt 1 ((n : ℝ) + 4) x) ∧
      moment (gaussianTilt 1 ((n : ℝ) + 4) x) (fun h => residual γ θ h n x) p
        ≤ ENNReal.ofReal C ∧
      ∀ᵐ h ∂gaussianTilt 1 ((n : ℝ) + 4) x,
        modelRatio γ θ h n x = residual γ θ h n x * ENNReal.ofReal
          (Real.exp (-deficit θ * (X h n x + (LQGMetric.Q γ - 2) * ((n : ℝ) + 4)))) ∧
        modelRatio γ θ h n x ≤ residual γ θ h n x *
          ENNReal.ofReal (Real.exp (-deficit θ * X h n x))

/-- U4.10-grid, p.50: ONE measurable good event controls all mesh costs,
barriers, oscillations, and all nearest-center chains. from: L4.3,
U4_10_ratio, U4_10_series. -/
def U4_10_grid : Prop :=
  ∀ θ ∈ Ioo (0 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0, ∃ b ≥ 0,
    ∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ y ≥ 1, ∃ G : Set PlaneField,
      MeasurableSet G ∧ pinnedLaw Gᶜ ≤ ENNReal.ofReal (C * (1 + y)^b * Real.exp (-y)) ∧
      G ⊆ barrier y ∧ ∀ h ∈ G,
        (∀ n : ℕ, ∀ x ∈ meshCenters n, ∀ j : ℕ,
          X h n x ∈ Icc (-y + j) (-y + j + 1) →
          residual γ θ h n x ≤ ENNReal.ofReal (C * Real.exp (deficit θ * j / 4)) ∧
          oscillation 10 (n + 4) x h ≤ C + (j : ℝ) / 3) ∧
        ∀ z ∈ testInterval, ∀ n : ℕ,
          modelRatio γ θ h (n + 1) (mesh (n + 1) z) ≤
            ENNReal.ofReal (C * Real.exp (deficit θ * y) *
              Real.exp (-deficit θ * (X h (n + 1) z + y) / 3))
end CriticalFK.S06
