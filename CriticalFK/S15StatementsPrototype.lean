import CriticalFK.S15DefsPrototype
import CriticalFK.S15StatementsEL
import CriticalFK.S15StatementsLocal
import CriticalFK.S12DefsObservations
import CriticalFK.S13DefsBlocks

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- D8.3-prototype, pp.142–143. Positive finite weighting gives the equivalent
probability experiment, and the countable FIRST valid annulus gives measurable
positive finite measurements, including the fallback one. This general selection
packet is applied to the actual owner-supplied annular comparisons.
from: P5.9, P5.16, P5.18, P6.1, T7.17, L7.18, D7.3, U8.2-localclass. -/
def D8_3_prototype : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : Prototype Ω),
    Measurable p.inputWeight → (∀ᵐ ω ∂p.sourceLaw, 0 < p.inputWeight ω) →
    0 < ∫⁻ ω, p.inputWeight ω ∂p.sourceLaw →
    (∫⁻ ω, p.inputWeight ω ∂p.sourceLaw) < ∞ →
    (∀ j k, MeasurableSet {ω | p.comparison j ω k}) →
    (∀ j k, Measurable (fun ω => p.annulusEL j ω k)) →
    (∀ j, ∀ᵐ ω ∂p.sourceLaw, ∀ k, p.comparison j ω k →
      0 < p.annulusEL j ω k ∧ p.annulusEL j ω k < ∞) →
    IsProbabilityMeasure p.law ∧ S14.SameFieldClass p.law p.sourceLaw ∧
    ∀ j, Measurable (p.measurement j) ∧
      ∀ᵐ ω ∂p.law, 0 < p.measurement j ω ∧ p.measurement j ω < ∞

/-- U8.3-buffer, p.143. Mandatory subcrossings of a measured Jordan annulus
give a supported near-extremal charging density. Small EL gives a confined unit
flow; neither statement assumes topological approximation preserves EL.
from: P5.16, D7.3, L7.4, L7.20, U8.1-traffic, U8.1-cylinder. -/
def U8_3_buffer : Prop :=
  ∀ (a : JordanRing ℂ) (Γ : Set (Curve ℂ)) (e r : ℝ),
    a.Jordan → 0 < e → 0 < r → MandatorySubcrossing Γ a.through →
    (ENNReal.ofReal e ≤ extremalLength volume a.through →
      ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧
        (∀ z ∉ a.domain, ρ z = 0) ∧
        (∀ γ ∈ Γ, ENNReal.ofReal r ≤ lineIntegral ρ γ) ∧
        energy volume ρ ≤ ENNReal.ofReal (2 * r^2 / e)) ∧
    (extremalLength volume a.through ≤ ENNReal.ofReal e →
      ∃ (Q : Measure (Curve ℂ)) (σ : ℂ → ℝ≥0∞),
        IsProbabilityMeasure Q ∧ Q a.through = 1 ∧ IsTrafficDensity volume Q σ ∧
        energy volume σ ≤ ENNReal.ofReal e)

/-- Fixed buffered witnesses, the G3 obligation. On any realized common array,
strict sandwiching must yield ONE countable intermediate code before a limit.
Parameters are the actual S12 test alphabet and all-lift family comparisons;
no existence of the required code is assumed in this statement.
from: P5.16, D7.3, L7.4, L7.20, U8.3-buffer. -/
def U8_3_buffer_fixed (A : ℕ → Measure ℂ)
    (wide measured : ℕ → Set (Curve ℂ)) (tests : ℕ → ℕ → Set (Curve ℂ))
    (unit : ℕ → ℝ≥0∞) : Prop :=
  ∀ e : ℝ≥0∞, 0 < e → e < ∞ →
    (∃ᶠ n in atTop, e * unit n ≤ extremalLength (A n) (measured n)) →
    ∃ q : ℕ, ∃ e' : ℝ≥0∞, 0 < e' ∧ e' < e ∧
      (∀ᶠ n in atTop, MandatorySubcrossing (wide n) (tests n q) ∧
        MandatorySubcrossing (tests n q) (measured n)) ∧
      ∀ᶠ n in atTop, e' * unit n ≤ extremalLength (A n) (tests n q)

/-- D8.3-quantile, p.143. Canonical lower quantiles are positive finite, monotone,
and satisfy both slack inequalities even at atoms. Small measurements occur
on a positive-probability LIMSUP event (repair G5), not necessarily eventually.
from: D8.3-prototype, U8.3-buffer; X-Measure. -/
def D8_3_quantile : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → Ω → ℝ≥0∞),
    (∀ j, Measurable (Z j)) →
    (∀ j, ∀ᵐ ω ∂P, 0 < Z j ω ∧ Z j ω < ∞) →
    (∀ j ε, 0 < ε → ε < 1 → 0 < lowerQuantile P (Z j) ε) ∧
    (∀ j ε ε', 0 < ε → ε ≤ ε' → ε' < 1 →
      lowerQuantile P (Z j) ε ≤ lowerQuantile P (Z j) ε') ∧
    ∀ ε : ℝ, 0 < ε → ε < 1/4 →
      (∀ j, ENNReal.ofReal (1 - 2*ε) ≤
          P {ω | ENNReal.ofReal (lowerQuantile P (Z j) ε / 2) ≤ Z j ω} ∧
        ENNReal.ofReal (ε/2) ≤
          P {ω | Z j ω ≤ ENNReal.ofReal (2 * lowerQuantile P (Z j) ε)}) ∧
      ENNReal.ofReal (ε/2) ≤ P (infinitelyOften
        (fun j => {ω | Z j ω ≤ ENNReal.ofReal (2 * lowerQuantile P (Z j) ε)}))

/-- U8.3-offset, p.143. Converted raw conditional payloads use the identical
kernels at every FIXED backward offset, jointly on a single countable extraction.
The arrays are fixed versions supplied by S13/S14, not arbitrary kernels for
which a universal equality is asserted. No i=i(j) assertion occurs.
from: U8.2-conversion, L7.21, L7.26, T7.17, T7.24. -/
def U8_3_offset {X V : Type} [MeasurableSpace X] [MeasurableSpace V]
    (P : Measure X) (κ : ℕ → Kernel X V) (converted : ℕ → ℕ → Kernel X V)
    (inputShift : ℕ → X → X) (rawEL shiftedEL : ℕ → ℕ → X → ℝ≥0∞) : Prop :=
  ∀ i, (∀ᵐ x ∂P, ∀ᶠ j in atTop,
    converted i j (inputShift i x) = κ (j-i) x ∧ rawEL i j x = shiftedEL i j x) ∧
    Real.exp ((i : ℝ) * Real.log 2) = (2 : ℝ)^i ∧
    Real.exp (2 * ((i : ℝ) * Real.log 2)) = (2 : ℝ)^(2*i)
end CriticalFK.S15
