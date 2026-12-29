import CriticalFK.S17DefsExtraction

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- Construction obligation implicit in D9.1/E9.1: winding/traversal budgets
are measurable random variables on the actual countable finite-walk reader.
from: D7.3, L7.4, finite planar separation. -/
def passage_budget_measurable : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (E : PassageData Ω O W), MeasurableReader E →
    ∀ (g : S15.ShellGeometry) (s : S15.Shell) (j : ℕ),
      Measurable (fun ω => windingCost E ω j g s) ∧
      Measurable (fun ω => traversalCost E ω j g s)

/-- U9.retest, p.157: strict comparisons re-pass buffered finite probability
tests under the ONE fixed prototype law. Reference cutoffs precede C,c and j.
Infinite lower comparison also excludes cheap winding circuits by marking a
positive-advance subarc, not by comparing coincident circuit endpoints.
from: D9.1, L2.10, U9.mesh, U9.traversal. -/
def U9_retest : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (O : Window)
    (W : ℕ → Type) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (E : PassageData Ω O W) (D : Ω → P02.Distance O)
      (g : S15.ShellGeometry) (s : S15.Shell),
    E.PositiveUnits → MeasurableReader E → Splicing E → Measurable D →
    OrdinaryBand O g s →
    (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (D ω) ∧ VanishingEdgeMesh E ω) →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ M a : ℝ, 0 < M ∧ 0 < a ∧
      (∀ C : ℝ≥0, Upper μ E D C → ∀ t : ℝ, (C : ℝ) * M < t →
        limsup (fun j => μ {ω | ENNReal.ofReal t < normalizedWinding E g s j ω}) atTop ≤
          ENNReal.ofReal η) ∧
      (∀ c : ℝ≥0, 0 < c → Lower μ E D c → ∀ t : ℝ, t < (c : ℝ) * a →
        limsup (fun j => μ {ω | normalizedTraversal E g s j ω < ENNReal.ofReal t}) atTop ≤
          ENNReal.ofReal η) ∧
      ((∀ c : ℝ≥0, Lower μ E D c) → ∀ t : ℝ,
        limsup (fun j => μ {ω | normalizedTraversal E g s j ω ≤ ENNReal.ofReal t}) atTop = 0 ∧
        limsup (fun j => μ {ω | normalizedWinding E g s j ω ≤ ENNReal.ofReal t}) atTop = 0)

/-- U9.regularization, p.159: strict budgets pass through open spatial margins;
failed lower tests retain a compact ordered record on a deterministic extraction.
General probability form: a.s. eventual upper realization / lower record
exclusion gives the corresponding liminf probability inequality. This makes
no claim that raw minimum graph costs are continuous in a field or chart.
from: D7.3, L7.4, U9.retest. -/
def U9_regularization : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (A : Set Ω) (B : ℕ → Set Ω), NullMeasurableSet A μ →
    (∀ j, NullMeasurableSet (B j) μ) →
    (∀ᵐ ω ∂μ, ω ∈ A → ∀ᶠ j in atTop, ω ∈ B j) →
      μ A ≤ liminf (fun j => μ (B j)) atTop) ∧
  (∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W)
    (ω : Ω) (K V : Set O) (x y : O) (t : ℝ≥0),
    ProtectedCertificate E ω K x y t → IsOpen V → K ⊆ V →
    E.PositiveUnits → OrderedWalkLaws E → ∀ ε η : ℝ≥0, 0 < ε → 0 < η →
      ∀ᶠ j in atTop, ∃ w : W j, E.available ω j w ∧
        dist (E.draw ω j w 0) x < ε ∧ dist (E.draw ω j w 1) y < ε ∧
        range (E.draw ω j w) ⊆ V ∧ E.cost ω j w ≤ (t : ℝ≥0∞) + η) ∧
  (∀ (Ω : Type) (O : Window) (W : ℕ → Type) (E : PassageData Ω O W),
    E.PositiveUnits → OrderedWalkLaws E → ∀ (ω : Ω) (K : Set O) (B : ℝ≥0),
    IsCompact K → ∀ w : (j : ℕ) → W j,
    (∀ j, E.available ω j (w j) ∧ range (E.draw ω j (w j)) ⊆ K ∧ E.cost ω j (w j) ≤ B) →
    ∃ (r : ℕ → ℕ) (x y : O) (R : CertificateRecord O),
      StrictMono r ∧ R.Coherent K x y B ∧ RealizesRecord (E.subsequence r) ω R)

end CriticalFK.S17
