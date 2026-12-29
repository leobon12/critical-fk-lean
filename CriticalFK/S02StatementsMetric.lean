import CriticalFK.S02DefsAnnuli
import CriticalFK.S01DefsLocal
import SupercriticalConformalCovariance.Rotation.Affine
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-! Statements only: no proof or theorem axiom is imported from the P01/P02
statement files. Their contracts are transcribed as propositions below. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S02

/-- U2.6-metric-input, pp.19–20: the critical normalization is nonvacuous.
from: X-DG-uniqueness, P01.exists_critical_parameter. -/
def CriticalMetricExists : Prop :=
  ∃ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D

/-- U2.6-metric-input, p.20: finite distances and both directions of topology.
Exact P01/P02 endpoint contract. from: X-DG-topology. -/
def CriticalTopology : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
      ∀ᵐ ω ∂P, (∀ x y : ℂ, (D (h ω)).1 (x, y) < ⊤) ∧
        IsHomeomorph (D (h ω)).pt ∧ P02.HasEuclideanTopology (D (h ω))

/-- U2.6-metric-input, p.20: all bounded sets and logarithmic exponents on one
conull event; the formula is off the diagonal. from: X-DG-topology. -/
def CriticalLogModulus : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
      ∀ᵐ ω ∂P, ∀ θ : ℝ, 0 < θ → θ < (ξ : ℝ) / 4 →
        ∀ U : Set ℂ, Bornology.IsBounded U → ∃ C : ℝ, 0 < C ∧
          ∀ x ∈ U, ∀ y ∈ U, x ≠ y → (D (h ω)).1 (x, y) ≤
            ENNReal.ofReal (C * (max 1 (Real.log (1 / ‖x - y‖))) ^ (-θ))

/-- U2.6-metric-input, pp.19–20: rotations as well as positive similarities.
from: X-DG-uniqueness, X-DG-rotation. -/
def ReferenceSimilarity : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
      ∀ a : ℂ, a ≠ 0 → ∀ b : ℂ, ∀ᵐ ω ∂P, ∀ x y : ℂ,
        (D (h ω)).1 (a * x + b, a * y + b) =
          (D (LQGMetric.addConst
            (GaussianLQG.rotDist (a / (‖a‖ : ℂ)) (LQGMetric.affineComp ‖a‖ b (h ω)))
            (2 * Real.log ‖a‖))).1 (x, y)

/-- U2.6-metric-input, p.20: exact homogeneity simultaneously in every height.
from: X-DG-uniqueness (Weyl axiom). -/
def ReferenceAllConstants : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
      ∀ᵐ ω ∂P, ∀ c : ℝ, ∀ x y : ℂ,
        (D (LQGMetric.addConst (h ω) c)).1 (x, y) =
          ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * (D (h ω)).1 (x, y)

/-- U2.6-metric-input, pp.19–20: strong locality/length/Weyl are retained in
IsCriticalDG; existence, endpoint topology and fixed rotations are conclusions.
from: CriticalMetricExists, CriticalTopology, CriticalLogModulus,
ReferenceSimilarity, ReferenceAllConstants. -/
def U2_6_metric_input : Prop :=
  CriticalMetricExists ∧ CriticalTopology ∧ CriticalLogModulus ∧
    ReferenceSimilarity ∧ ReferenceAllConstants

/-- L2.10 interface bridge, p.20: the S01 pinned-law definition and legacy P02
quotient-law definition express the same local class. No AC theorem is assumed.
from: D2.1, X-GFF-normalization, X-CameronMartin. -/
def LocalACBridge : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window) (h : Ω → Fld U), Measurable h →
    (S01.LocalAC U (P.map h) ↔ P02.LocallyAC U P h)

/-- L2.10, p.20: measurable all-height versions, compatible internalization,
finite connected-domain length metrics, local geodesics, smooth Weyl and pasting.
The selected version uses one fixed normalization D. from: D2.1, L2.2,
U2_6_metric_input, LocalACBridge. -/
def L2_10 : Prop :=
  LocalACBridge ∧ ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    P02.LocalMetricSystem ξ D (localMetric ξ D) ∧ LocalSimilarity (localMetric ξ D)

/-- E2.6 analytic part, p.21: tangent-normalized forward and inverse maps tend
smoothly to identity, uniformly over compact centers. All finite derivative
orders are retained; no simultaneous stochastic assertion over centers.
from: deterministic holomorphic Taylor estimates. -/
def E2_6_analytic : Prop :=
  ∀ (U V : Window) (f : CoordinateChange U V) (K : Set ℂ),
    IsCompact K → K ⊆ (U : Set ℂ) →
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ p ∈ K, ∀ r : ℝ, 0 < r → r < r₀ →
        Metric.closedBall p (8 * r) ⊆ (U : Set ℂ) ∧
        ∀ z : ℂ, ‖z‖ ≤ 8 →
          ‖iteratedDeriv k (normalizedMap f.forward p r) z - iteratedDeriv k id z‖ < ε ∧
          ‖iteratedDeriv k (normalizedInverse f.forward f.inverse p r) z -
            iteratedDeriv k id z‖ < ε

/-- E2.6 field identity, p.21: the inverse normalized coordinate carries charge
two. The tangent derivative modulus cancels, leaving exactly 2 log r. The
identity is on B when its closure and inverse images lie in the stated domains.
from: distributional change of variables and chain rule. -/
def E2_6_fields : Prop :=
  ∀ (U V : Window) (f : CoordinateChange U V) (p : ℂ), p ∈ (U : Set ℂ) →
    ∀ r : ℝ, 0 < r →
    (∀ z ∈ closure (annulusA : Set ℂ), p + r * z ∈ (U : Set ℂ)) →
    (∀ z ∈ closure (annulusB : Set ℂ),
      normalizedInverse f.forward f.inverse p r z ∈ (annulusA : Set ℂ)) →
    (∀ z ∈ closure (annulusB : Set ℂ),
      f.forward p + r * deriv f.forward p * z ∈ (V : Set ℂ)) →
    ∀ h : Fld U,
      pullAdd annulusB (normalizedInverse f.forward f.inverse p r)
        (fun z => 2 * Real.log ‖deriv (normalizedInverse f.forward f.inverse p r) z‖)
        (pullAdd annulusA (fun z => p + r * z) (fun _ => 0) h) =
      shift (pullAdd annulusB (fun z => f.forward p + r * deriv f.forward p * z)
        (fun _ => 2 * Real.log ‖r * deriv f.forward p‖) (f.push h))
          (-(2 * Real.log r))

/-- E2.6 metric normalization, p.21: old rescaled internal distances have
factor r^(2ξ), interpreted as exp(2ξ log r), including the exact domain.
from: L2_10, U2_6_metric_input. -/
def E2_6_metric : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (U : Window) (h : Ω → Fld U), P02.LocallyAC U P h →
      ∀ (p : ℂ) (r : ℝ), 0 < r →
      (∀ z ∈ (annulusA : Set ℂ), p + r * z ∈ (U : Set ℂ)) →
      ∀ᵐ ω ∂P, ∀ (x y : annulusA) (hx : p + r * (x : ℂ) ∈ (U : Set ℂ))
        (hy : p + r * (y : ℂ) ∈ (U : Set ℂ)),
        P02.internalDistance (localMetric ξ D U (h ω))
          {z | ∃ w ∈ (annulusA : Set ℂ), (z : ℂ) = p + r * w}
          ⟨p + r * (x : ℂ), hx⟩ ⟨p + r * (y : ℂ), hy⟩ =
        ENNReal.ofReal (Real.exp (2 * (ξ : ℝ) * Real.log r)) *
          localMetric ξ D annulusA (pullAdd annulusA (fun z => p + r * z)
            (fun _ => 0) (h ω)) (x, y)

/-- E2.6, p.21: full normalization, including inverse map and common factor.
from: E2_6_analytic, E2_6_fields, E2_6_metric. -/
def E2_6 : Prop := E2_6_analytic ∧ E2_6_fields ∧ E2_6_metric

/-- D2.11, p.21: successful means exactly the three crossing/circle/loop tests.
Positive scales and the closed 8r buffer are explicit. from: definition. -/
def D2_11 : Prop :=
  ∀ (U : Window) (d e : U × U → ℝ≥0∞) (δ C : ℝ) (p : ℂ) (r : ℝ),
    Successful d e δ C p r ↔
      0 < δ ∧ 0 < C ∧ 0 < r ∧ Metric.closedBall p (8 * r) ⊆ (U : Set ℂ) ∧
      (∀ γ : C(unitInterval, U), BandCrossing p r 2 4 γ →
        e (γ 0, γ 1) ≤ ENNReal.ofReal (1 + δ) * rawLength d γ) ∧
      (∀ x y : U, ‖(x : ℂ) - p‖ = 2 * r → ‖(y : ℂ) - p‖ = 2 * r →
        d (x, y) ≤ ENNReal.ofReal C * crossingCost d p r 2 4) ∧
      ∃ γ : C(unitInterval, U), WindsOne γ p ∧
        (∀ t, 2 * r < ‖(γ t : ℂ) - p‖ ∧ ‖(γ t : ℂ) - p‖ < 3 * r) ∧
        rawLength e γ < ⊤ ∧ rawLength e γ ≤ ENNReal.ofReal C * crossingCost d p r 1 2

end CriticalFK.S02
