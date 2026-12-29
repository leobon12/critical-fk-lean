import CriticalFK.S06DefsImages

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.S06
open CriticalFK.S04

/-- U4.7-families, p.51: arbitrary conditional kernels with the specified
marked-disk MARGINALS satisfy countable upper-cost union bounds. Bounded-density
localization costs exactly L; no independence across children or embeddings.
Both whole-boundary and grid-arc versions use functions chosen BEFORE the
conditioning kernel. The common lower event is supplied separately by U4.7-images.
Stopping-time selections use the actual marginal law of L4.7, not bad-image selection.
from: U4_7_whole, U4_7_grid, U4_7_images, P4.6, L4.7, conditional Markov and Tonelli. -/
def U4_7_families : Prop :=
  ∀ M > 0, ∃ θ ∈ Ioo (1/2 : ℝ) 1, ∃ γ₀ ∈ Ioo gamma0 (2 : ℝ), ∃ C > 0,
    ∃ H : ℝ → DiskState → ℝ≥0∞, ∃ T : ℝ → ℝ → DiskState → ℝ≥0∞,
      (∀ γ, Measurable (H γ) ∧ Measurable (fun p : ℝ × DiskState => T γ p.1 p.2)) ∧
      (∀ γ ∈ Ioc γ₀ (2 : ℝ), ∀ s > 0,
        (∀ᵐ d ∂diskLaw γ s, ImageBound γ d.1 boundaryCircle (H γ d)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (1/8), ∀ᵐ d ∂diskLaw γ s, ∀ A : Set ℂ,
          ShortArc d.2.2 δ A → ImageBound γ d.1 A (T γ δ d)) ∧
      ∀ {B Ω : Type} [MeasurableSpace B] [MeasurableSpace Ω]
        (ρ : Measure B) (κ : Kernel B Ω) (d : ℕ → Ω → DiskState)
        (s δ : ℕ → B → ℝ) (L : ℝ),
        (∀ i, Measurable (d i)) → (∀ i, Measurable (s i) ∧ Measurable (δ i)) →
        1 ≤ L → ∀ γ ∈ Ioc γ₀ (2 : ℝ),
        (∀ᵐ b ∂ρ, ∀ i, 0 < s i b ∧ δ i b ∈ Ioo (0 : ℝ) (1/8) ∧
          (κ b).map (d i) ≤ ENNReal.ofReal L • diskLaw γ (s i b)) →
        ∀ t > 0, ∀ᵐ b ∂ρ,
          κ b {ω | ∃ i, ENNReal.ofReal t < H γ (d i ω)} ≤
            ENNReal.ofReal (L * C * t^(-M)) *
              ∑' i : ℕ, ENNReal.ofReal ((s i b)^(beta γ * M)) ∧
          κ b {ω | ∃ i, ENNReal.ofReal t < T γ (δ i b) (d i ω)} ≤
            ENNReal.ofReal (L * C * t^(-M)) *
              ∑' i : ℕ, ENNReal.ofReal
                ((s i b)^(beta γ * M) * (δ i b)^(alpha γ θ * M - 1))
end CriticalFK.S06
