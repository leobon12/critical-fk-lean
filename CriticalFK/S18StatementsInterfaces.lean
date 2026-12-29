import CriticalFK.S18StatementsModification
import CriticalFK.S18StatementsUnits
import CriticalFK.S02DefsMetric

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S18

/-- Quantile nondegeneracy is a theorem obligation, not part of A's data.
The two strict atom bounds handle both zero-cost and missing-circuit outcomes.
from: continuity of finite measures on nested intervals. -/
def Quantile_nonzero_finite : Prop :=
  ∀ (ν : Measure ℝ≥0∞) (ε : ℝ), IsProbabilityMeasure ν → 0 < ε → ε < 1 →
    ν {0} < ENNReal.ofReal (1 - ε) → ν {∞} < ENNReal.ofReal ε →
    0 < windingQuantile ν ε ∧ windingQuantile ν ε < ∞

/-- E9.1's loose quantile bands, including atoms. A nondegenerate winding
law, rather than an assumed continuous distribution, is sufficient.
from: Quantile_nonzero_finite, measure continuity. -/
def Quantile_bands : Prop :=
  ∀ (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ), 0 < ε → ε < 1 / 2 →
    (∀ᶠ j in atTop, IsProbabilityMeasure (ν j) ∧
      ν j {0} < ENNReal.ofReal (1 - ε) ∧ ν j {∞} < ENNReal.ofReal ε) →
    QuantileBands ν ε

/-- Actual model obligation: eventually A uses the genuine quantile branch.
from: E9.1, L9.3, finite-map topological winding witnesses. -/
def A_winding_valid (ν : ℕ → Measure ℝ≥0∞) (ε : ℝ) : Prop :=
  ∀ᶠ j in atTop, IsProbabilityMeasure (ν j) ∧
    0 < windingQuantile (ν j) ε ∧ windingQuantile (ν j) ε < ∞ ∧
    A ν ε j = (windingQuantile (ν j) ε).toReal

/-- Actual field, metric and joint retained-coordinate measurability.
All measures remain Measure until these facts are proved. The metric target
has P02's Borel algebra; the field has its test-evaluation algebra.
from: L2.10, P8.7, L8.8, P8.9, source/profile construction. -/
def Modification_measurable {Ω I X : Type} [MeasurableSpace Ω]
    [MeasurableSpace I] [MeasurableSpace X] {O : Window} {W : ℕ → Type}
    (x : ModificationInput Ω I X O W) : Prop :=
  IsProbabilityMeasure x.law ∧ Measurable x.field ∧ Measurable x.metric ∧
    ∀ s, MeasurableSet (x.successful s) ∧ Measurable (x.inner s) ∧ Measurable (x.exterior s)

/-- Measurable versions for the countable test basis, with completion allowed
for certificate infima. The common event over all paths remains inside UpperAt.
from: D9.1, L9.4, owner regularized marked-observation construction. -/
def Comparison_versions {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (x : ComparisonInput Ω O W) (patch : ℕ → Set O) (anchor : ℕ → O) : Prop :=
  (∀ r, Measurable (x.metric r)) ∧
    (∀ r j (w : W j), MeasurableSet {ω | (x.passage r).available ω j w} ∧
      Measurable (fun ω => (x.passage r).edges ω j w) ∧
      Measurable[‹MeasurableSpace Ω›, borel (C(unitInterval, O))]
        (fun ω => (x.passage r).draw ω j w)) ∧
    ∀ r μ, μ ∈ x.laws r → IsProbabilityMeasure μ ∧
      ∀ n a b, AEMeasurable
        (fun ω => S17.F_U (x.passage r) ω (patch n) (anchor a) (anchor b)) μ

/-- Every hit and output count is measurable; the event is not normalized.
from: U9.5a, countable strict interval tests, finite shell enumeration. -/
def Visits_measurable {Ω : Type} [MeasurableSpace Ω] (v : VisitInput Ω) : Prop :=
  IsProbabilityMeasure v.inputLaw ∧ IsProbabilityMeasure v.outputLaw ∧
    MeasurableSet v.event ∧ (∀ N, MeasurableSet (v.relaxed N)) ∧
    (∀ N e, MeasurableSet (v.hit N e) ∧ MeasurableSet (v.eligible N e)) ∧
    (∀ N, Measurable (v.inputWeight N) ∧ Measurable (v.outputWeight N)) ∧
    ∀ N e, e ∈ v.entries N → (N : ℤ) ≤ v.label N e ∧ v.label N e ≤ 2 * N

/-- E9.4 metric part, p.161: added height has the reciprocal reference-unit
factor. No nonconstant Weyl identity for graph costs is asserted.
from: L2.10, D9.1. -/
def E9_4_metric : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), P02.IsCriticalDG ξ D →
    ∀ (O : Window) (h : Fld O) (i : ℤ) (p q : O),
      S02.localMetric ξ D O (shift h (i * Real.log 2)) (p, q) =
        ENNReal.ofReal ((weight ξ i)⁻¹) * S02.localMetric ξ D O h (p, q)

/-- E9.5 geometric/model part, p.162. The cutoffs concern the compensated
reference metric and an actual protected certificate across opposite faces.
The supplied shifted metric and proposal reader come from L7.21/L8.8.
from: L9.5, E9.5, L2.10. -/
def E9_5_model {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (proposal : ℤ → S17.PassageData Ω O W)
    (shiftedMetric : ℤ → Ω → P02.Distance O) (labels : Set ℤ)
    (face : ℤ → Fin 2 → Set O) (corridor : ℤ → Set O)
    (ξ c₁ : ℝ) : Prop :=
  ∃ a' A' p₁ : ℝ, 0 < a' ∧ a' < A' ∧ 0 < p₁ ∧
    ∀ i ∈ labels, ∃ event : Set Ω, MeasurableSet event ∧
      ENNReal.ofReal p₁ ≤ μ event ∧ ∀ ω ∈ event,
      ∃ (q₀ q₁ : O) (K : Set O) (budget : ℝ≥0),
        q₀ ∈ face i 0 ∧ q₁ ∈ face i 1 ∧ IsCompact K ∧ K ⊆ corridor i ∧
        let d := P02.internalDistance (shiftedMetric i ω) (corridor i) q₀ q₁
        ENNReal.ofReal (a' * weight ξ i) ≤ d ∧
        d ≤ ENNReal.ofReal (A' * weight ξ i) ∧
        S17.ProtectedCertificate (proposal i) ω K q₀ q₁ budget ∧
        (budget : ℝ≥0∞) ≤ ENNReal.ofReal c₁ * d

/-- E9.7 geometric part, p.163. The independent first-hit infima are
charged on opposite sides of an actual hole visit. Internal distances, rather
than a possibly nonexistent global minimizing curve, specify the first costs.
from: L2.10, E9.4, E9.7. -/
def E9_7_geometric : Prop :=
  ∀ {O : Window} (d : P02.Distance O) (V : Set O) (center : ℂ)
    (r ρ a w L : ℝ) (p₀ p₁ : O) (γ : C(ℝ, O)),
    P02.IsLocalLengthMetric d → 0 < ρ → ρ < r → 0 < a → 0 < w →
    r < dist p₀.1 center → r < dist p₁.1 center →
    ArcGeodesic d V p₀ p₁ L γ →
    (∃ t ∈ Icc 0 L, dist (γ t).1 center ≤ ρ) →
    (∀ x y : O, dist x.1 center = r → dist y.1 center ≤ ρ →
      ENNReal.ofReal (a * w) ≤ P02.internalDistance d V x y) →
    let circle : Set O := {z | dist z.1 center = r}
    let l₀ := ⨅ z ∈ circle, P02.internalDistance d V p₀ z
    let l₁ := ⨅ z ∈ circle, P02.internalDistance d V p₁ z
    l₀ < ∞ ∧ l₁ < ∞ ∧ l₀ + l₁ + ENNReal.ofReal (2 * a * w) ≤ ENNReal.ofReal L ∧
    ∀ ε : ℝ≥0, 0 < ε → ∀ p ∈ ({p₀, p₁} : Set O),
      ∃ η : C(unitInterval, O), η 0 = p ∧ η 1 ∈ circle ∧ range η ⊆ V ∧
        (∀ t : unitInterval, t < 1 → r < dist (η t).1 center) ∧
        P02.curveLength d η < (⨅ z ∈ circle, P02.internalDistance d V p z) + ε

end CriticalFK.S18
