import CriticalFK.S15DefsTrials
import CriticalFK.S15DefsBackground

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- U8.2-localclass, pp.138–139. On strict ordinary inner patches the explicit
full-gauge critical cylinder representative and an ordinary GFF with an actual
free height have the SAME null sets, jointly with J modulo its single period.
This is two-way actual-height equivalence, the repair G8 to one-way pinned AC.
from: E2.5, L2.7, P5.9, P5.18; X-BES, X-Gaussian. -/
def U8_2_localclass : Prop :=
  ∀ (U : Window) (R : ℝ) (ρ : Test U),
    IsCompact (closure (points U)) → closure (points U) ⊆ Metric.ball 0 R →
    (∫ z : ℂ, ρ z) = 1 →
    IsProbabilityMeasure (exteriorGauge R) ∧
    Measurable (gaugePair U) ∧
    S14.SameFieldClass (prototypePairLaw U R) (ordinaryPairLaw U ρ)

/-- U8.2-conversion, p.139. Charge two, perimeter exp τ, area exp(2τ),
critical reference metric exp(ξτ), inverse discrete perimeter-count unit,
and no multiplier for raw EL. These are fixed conversions before extraction.
from: T1.1, L7.21, L7.26, E7.2, U8.1-conformal. -/
def U8_2_conversion : Prop :=
  (∀ (U : Window) (z : ℂ) (r d : ℝ) (i : ℤ)
      (h : PlaneField) (J : S10.AuxiliaryField),
    (zoomPair U z r (labelHeight d i) h J).1 =
      shift (MoT.S03F1.comp U (fun w => z + r * w) h)
        (2 * Real.log r + (i : ℝ) * Real.log 2 + d)) ∧
  (∀ (U : Window) (h : Fld U) (τ : ℝ),
    S01.criticalChaos (shift h τ) = ENNReal.ofReal (Real.exp (2 * τ)) • S01.criticalChaos h) ∧
  (∀ (d : ℝ) (i : ℤ),
    S14.boundaryFactor (labelHeight d i) = (2 : ℝ) ^ i * Real.exp d ∧
    S14.areaFactor (labelHeight d i) = (2 : ℝ) ^ (2 * i) * Real.exp (2 * d) ∧
    Real.exp (-(labelHeight d i)) * Real.exp (labelHeight d i) = 1) ∧
  (∀ (A : Measure ℂ) (Γ : Set (Curve ℂ)) (c : ℝ≥0∞), 0 < c → c < ∞ →
    weightedEL A (fun _ => c) Γ = extremalLength A Γ)

/-- P8.1, pp.139–142. All-point aligned shells for a positive fraction of labels,
with finite measurable selections, exponential radii and per-label bounded overlap.
The general local-kernel formulation retains a SINGLE catalogue for all labels.
Localized prototype and target laws have explicit actual-height representatives.
from: U8.2-candidates, U8.2-tilt, U8.2-stops, U8.2-clumps,
U8.2-harmonic, U8.2-delay, U8.2-trials, U8.2-overlap, P5.16, L7.20. -/
def P8_1 : Prop := AlignedShellConclusion

/-- U8.2-candidates, p.140. One truncation of a common finite catalogue works
at every label. A SINGLE enclosing-law density cutoff and a squared-likelihood
bound give the subsequent transport, without one factor per grid point.
from: T7.24, C7.25, L7.22, E7.2, U8.2-localclass; X-Gaussian, X-Measure. -/
def U8_2_candidates : Prop :=
  ∀ (L Y V : Type) [MeasurableSpace L] [MeasurableSpace Y] [MeasurableSpace V]
    (μ : Measure L) [IsProbabilityMeasure μ] (c : S14.AtomCatalogue L Y),
    c.IsMeasurable → (∀ᵐ l ∂μ, c.ValidAt l) →
    ∀ η : ℝ≥0∞, 0 < η →
    ∃ M : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧ μ (c.truncationBad M δ) < η ∧
      ∀ (Q : ℤ → Kernel L (ℕ → V)) [∀ i, IsMarkovKernel (Q i)]
        (bad : ℤ → L → ℕ → Set V),
        (∀ i j, MeasurableSet {p : L × V | p.2 ∈ bad i p.1 j}) →
        ∀ i,
          (μ ⊗ₘ Q i) {p | ∃ j < c.count p.1, p.2 j ∈ bad i p.1 j} ≤
            η + δ⁻¹ * ∫⁻ l, ∑ j ∈ Finset.range (c.count l),
              c.weight l j * Q i l {v | v j ∈ bad i l j} ∂μ

/-- Density/CM portion of U8.2-candidates, kept in the same dependency packet.
A square-root bound is from an L² likelihood bound, with exact exp(C/2).
from: U8.2-candidates; X-Measure, X-Gaussian. -/
def U8_2_candidates_transport : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D L : Ω → ℝ≥0∞), Measurable D → Measurable L →
    ∀ (A : Set Ω) (H : ℝ≥0∞) (C : ℝ), MeasurableSet A →
      (P.withDensity D) A ≤ (P.withDensity D) {ω | H < D ω} + H * P A ∧
      ((∫⁻ ω, (L ω)^2 ∂P) ≤ ENNReal.ofReal (Real.exp C) →
        (P.withDensity L) A ≤ ENNReal.ofReal (Real.exp (C / 2)) * (P A) ^ (1/2 : ℝ))
end CriticalFK.S15
