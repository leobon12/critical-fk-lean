import CriticalFK.S15DefsBudgets
import CriticalFK.S15StatementsPrototype

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.S15

/-- P8.3, pp.145–147. For the fixed actual prototype, every sufficiently small
fixed quantile level has an eventual deterministic positive lower EL scale.
The prototype is a parameter because the owner's full comparison coupling is
not a canonical global constant; the assertion is a GOAL on it, not an assumption.
from: U8.5-record, U8.5-charge, U8.5-advance, U8.5-tight,
U8.5-occupation, U8.5-tangent, U8.5-transverse. -/
def P8_3 {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1/4 ∧
    ∀ ε : ℝ, 0 < ε → ε < ε₀ → PositiveLowerScale (p.quantile ε)

/-- E8.1, p.145. Positive extended liminf; infinity is allowed, so this is
exactly the eventual deterministic lower bound, with no upper-scale assertion.
from: P8.3. -/
def E8_1 {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1/4 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
    0 < Filter.liminf (fun j => ENNReal.ofReal (p.quantile ε j)) atTop

/-- U8.5-record, pp.145–146. Positive sequences with zero liminf have diverging
record-low subsequences, controlling every fixed backward offset. One common
catalogue truncation can then precede the choice of a quantile probability.
This scalar portion is general; it assumes no shell/prototype theorem.
from: D8.3-quantile, T7.24, C7.25, U8.3-offset. -/
def U8_5_record : Prop :=
  ∀ b : ℕ → ℝ, (∀ j, 0 < b j) →
    Filter.liminf (fun j => ENNReal.ofReal (b j)) atTop = 0 →
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k => b (j k)) atTop (𝓝 0) ∧
      (∀ k, RecordLow b (j k)) ∧
      ∀ i : ℕ, ∀ᶠ k in atTop, i ≤ j k ∧ b (j k) ≤ b (j k - i)

/-- Common-vector quantifier order in U8.5-record. Catalogue truncation is
chosen before the countersequence index and ALL its readout labels.
from: T7.24, C7.25, U8.3-offset. -/
def U8_5_record_common : Prop :=
  ∀ (L Y : Type) [MeasurableSpace L] [MeasurableSpace Y]
    (P : Measure L) [IsProbabilityMeasure P] (c : S14.AtomCatalogue L Y)
    (ε : ℕ → ℝ), c.IsMeasurable → (∀ᵐ x ∂P, c.ValidAt x) →
    (∀ l, 0 < ε l) → Tendsto ε atTop (𝓝 0) →
    ∀ η H : ℝ, 0 < η → 0 < H →
      ∃ M : ℕ, ∃ δ : ℝ≥0∞, 0 < δ ∧ δ < ∞ ∧
        P (c.truncationBad M δ) < ENNReal.ofReal η ∧
        ∃ l₀, ∀ l ≥ l₀, ENNReal.ofReal (H * ε l) / δ < ENNReal.ofReal η

/-- U8.5-charge, p.146. Grouping by N+1 LABELS gives a constant energy bound;
there is no factor counting the exponentially many spatial levels. General
finite packing lemma with all normalizations displayed (the harmless constant 4).
from: P8.1, U8.2-overlap, U8.3-buffer. -/
def U8_5_charge : Prop :=
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (m N M : ℕ) (label : Fin m → ℤ) (r : Fin m → ℝ)
    (f : Fin m → X → ℝ≥0∞) (b C V : ℝ),
    1 ≤ N → 0 < b → 0 ≤ C → 0 ≤ V →
    (∀ s, (N : ℤ) ≤ label s ∧ label s ≤ 2*N) →
    (∀ s, Measurable (f s)) →
    (∀ i x, (Finset.univ.filter (fun s => label s = i ∧ f s x ≠ 0)).card ≤ M) →
    (∀ i, (∑ s ∈ Finset.univ.filter (fun s => label s = i), (r s)^2) ≤ V) →
    (∀ s, ENNReal.ofReal b * energy A (f s) ≤ ENNReal.ofReal (C * (r s)^2)) →
      ENNReal.ofReal b * energy A (chargeDensity N f) ≤ ENNReal.ofReal (4 * M * C * V)

/-- U8.5-advance, p.146. Actual finite shell densities charge EVERY projected
path piece, with the max-radius error. Parameters are the chosen finite covers
and densities from U8.3-buffer; the assertion is not restricted to typical paths.
The finite-interval clause removes the error before increasing the interval cap.
from: P8.1, U8.5-charge. -/
def U8_5_advance {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (ψ : ℕ → C(X, ℂ)) (g : ℕ → ℕ → X → ℝ≥0∞)
    (U : Set ℂ) (a : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ N : ℕ in atTop, ∀ᶠ j in atTop,
      ∀ γ : Curve X, Set.range (ψ j ∘ γ) ⊆ U →
        ENNReal.ofReal (c * projectedDiameter (ψ j) γ - C * Real.exp (-a*N)) ≤
          lineIntegral (g N j) γ ∧
        ∀ (n : ℕ) (t : Fin (n+1) → Time), StrictMono t →
          ENNReal.ofReal (c * partitionAdvance ((ψ j).comp γ) n t -
            C * Real.exp (-a*N) * n) ≤ lineIntegral (g N j) γ

/-- U8.5-tight, p.146. Bounded expected counts at every fixed resolution yield
measurable increasing clocks and tight continuous path laws. This GENERAL
criterion also covers the projected small-energy flows after charge/advance.
No rectifiability or variation bound is assumed here (repair G6).
from: D8.3-quantile, U8.1-cylinder, U8.1-traffic, U8.5-charge, U8.5-advance. -/
def U8_5_tight_criterion : Prop :=
  ∀ (Q : ℕ → Measure (Curve ℂ)) (K : Set ℂ) (δ : ℝ),
    IsCompact K → 0 < δ → (∀ j, FlowIn (Q j) K δ) →
    (∀ s : ℝ, 0 < s → ∃ C : ℝ≥0∞, C < ∞ ∧
      ∀ᶠ j in atTop, ∫⁻ γ, exitCount γ s ∂Q j ≤ C) →
    ∃ reparam : ℕ → Curve ℂ → Curve ℂ,
      (∀ j, Measurable (reparam j)) ∧
      (∀ j γ, ∃ f : Time ≃ₜ Time, IncreasingClock f ∧
        reparam j γ = γ.comp (⟨f, f.continuous⟩ : C(Time, Time))) ∧
      IsTightMeasureSet {ν | ∃ j, ν = (Q j).map (reparam j)} ∧
      ∃ (j : ℕ → ℕ) (Qlim : Measure (Curve ℂ)), StrictMono j ∧
        S09.FiniteWeakly (fun k => (Q (j k)).map (reparam (j k))) Qlim ∧ FlowIn Qlim K δ

/-- U8.5-occupation, pp.146–147. The limiting occupation measure satisfies
C sqrt(area), is finite, nonzero, and absolutely continuous. This criterion is
GENERAL and deliberately gives neither bounded nor L² occupation density.
from: U8.5-tight, U8.5-charge, U8.5-advance; X-Measure, X-Rectifiable. -/
def U8_5_occupation_criterion : Prop :=
  ∀ (Q : Measure (Curve ℂ)) (K : Set ℂ) (δ C : ℝ),
    IsCompact K → FlowIn Q K δ → 0 < δ → 0 < C →
    (∀ U : Set ℂ, IsOpen U →
      (∫⁻ γ, arcMeasure γ U ∂Q) ≤ ENNReal.ofReal C * (volume U) ^ (1/2 : ℝ)) →
    IsFiniteMeasure (traffic Q) ∧ traffic Q ≪ (volume : Measure ℂ) ∧
      0 < traffic Q univ ∧
      (∀ᵐ (γ : Curve ℂ) ∂Q, eVariationOn γ univ < ∞) ∧
      ∀ A : Set ℂ, MeasurableSet A →
        traffic Q A ≤ ENNReal.ofReal C * (volume A) ^ (1/2 : ℝ)
/-- U8.5-tight, p.146, application to the actual projected small-energy flows.
The exit bounds are CONCLUSIONS here; the general criterion above handles clocks.
from: D8.3-quantile, U8.1-cylinder, U8.1-traffic, U8.5-charge, U8.5-advance. -/
def U8_5_tight (Q : ℕ → Measure (Curve ℂ)) (K : Set ℂ) (δ : ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → ∃ C : ℝ≥0∞, C < ∞ ∧
    ∀ᶠ j in atTop, ∫⁻ γ, exitCount γ s ∂Q j ≤ C) ∧
  ∃ reparam : ℕ → Curve ℂ → Curve ℂ,
    (∀ j, Measurable (reparam j)) ∧
    (∀ j γ, ∃ f : Time ≃ₜ Time, IncreasingClock f ∧
      reparam j γ = γ.comp (⟨f, f.continuous⟩ : C(Time, Time))) ∧
    IsTightMeasureSet {ν | ∃ j, ν = (Q j).map (reparam j)} ∧
    ∃ (j : ℕ → ℕ) (Qlim : Measure (Curve ℂ)), StrictMono j ∧
      S09.FiniteWeakly (fun k => (Q (j k)).map (reparam (j k))) Qlim ∧ FlowIn Qlim K δ

/-- U8.5-occupation, pp.146–147, actual limiting flow. The square-root area
estimate is a CONCLUSION, with finite-cap errors removed first. G6 repair.
from: U8.5-tight, U8.5-charge, U8.5-advance; X-Measure, X-Rectifiable. -/
def U8_5_occupation (Q : Measure (Curve ℂ)) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    (∀ U : Set ℂ, IsOpen U → traffic Q U ≤ ENNReal.ofReal C * (volume U)^(1/2 : ℝ)) ∧
    IsFiniteMeasure (traffic Q) ∧ traffic Q ≪ (volume : Measure ℂ) ∧
    0 < traffic Q univ ∧ (∀ᵐ (γ : Curve ℂ) ∂Q, eVariationOn γ univ < ∞)
end CriticalFK.S15
