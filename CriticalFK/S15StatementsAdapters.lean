import CriticalFK.S15DefsRealizations
import CriticalFK.S15DefsFlag
import CriticalFK.S15StatementsBudgets
import CriticalFK.S04DefsLimits
import CriticalFK.ST2Metric
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Additional physical/analytic clauses of the map packets, kept separate to
make each missing realization or measurable-version obligation visible. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S15

/-- D8.1-EL, p.138, raw flag area normalization. There are 4n equilateral flags
of Euclidean area sqrt(3)/4. Normalized ST1.area is NOT interchangeable with it.
from: ST1 flag geometry; D7.3. -/
def D8_1_flag_area : Prop :=
  ∀ (n : ℕ+) (M : ST1.PlanarMap n),
    flagBackgroundArea M.val = ENNReal.ofReal ((n : ℝ) * Real.sqrt 3) • ST1.area M.val ∧
    flagBackgroundArea M.val univ = ENNReal.ofReal ((n : ℝ) * Real.sqrt 3)

/-- D8.1-EL, p.138, bridge to derivative-based library EL: Lipschitz clocks
only. Singular continuous clocks retain the genuine arclength definition.
from: X-Rectifiable; D8.1-EL. -/
def D8_1_derivative_bridge : Prop :=
  ∀ (f : ℝ → ℂ) (K : ℝ≥0) (hf : LipschitzWith K f) (ρ : ℂ → ℝ≥0∞),
    Measurable ρ →
    lineIntegral ρ (⟨fun t : Time => f t, hf.continuous.comp continuous_subtype_val⟩) =
      ∫⁻ t in Icc (0 : ℝ) 1, ρ (f t) * ENNReal.ofReal ‖deriv f t‖

/-- U8.2-conversion, p.139, actual critical edge measure. The selected version
is compared a.e. under its local GFF law, never pointwise on arbitrary junk fields.
`I` is a flat edge as in S04 (open, with `U` on one side): on a set without interior
the vague limit is not unique.
from: T1.1, S04 critical boundary covariance, L7.21, L7.26. -/
def U8_2_conversion_boundary : Prop :=
  ∀ (U : Window) (I : Set ℝ) (P : Measure (Fld U)) [IsProbabilityMeasure P],
    MoT.Anc.FlatEdge U I → MoT.Anc.LocGFFEdge U I P → ∀ c : ℝ, ∀ᵐ h ∂P,
      S04.boundaryCritical U I (shift h c) =
        ENNReal.ofReal (Real.exp c) • S04.boundaryCritical U I h

/-- U8.2-conversion, p.139, reference metric only. No Weyl rule for extracted
graph costs is inferred. The exponent is the fixed critical metric exponent ξ.
from: T1.1, critical strong metric Weyl/coordinate covariance. -/
def U8_2_conversion_metric : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
      ∀ c : ℝ, ∀ᵐ ω ∂P, ∀ u v : ℂ,
        (D (LQGMetric.addConst (h ω) c)).1 (u,v) =
          ENNReal.ofReal (Real.exp ((ξ : ℝ) * c)) * (D (h ω)).1 (u,v)

/-- U8.2-overlap, p.142, exact permissible perturbation support. Outer circles
strictly outside the support see zero added field; coarser/neighbor circles use
this same inequality. Arbitrary local perturbations are NOT asserted harmless.
from: U8.2-delay, U8.2-harmonic; deterministic geometry. -/
def U8_2_overlap_support : Prop :=
  ∀ (z c : ℂ) (r R : ℝ) (φ : ℂ → ℝ),
    0 < r → dist c z + r < R → tsupport φ ⊆ Metric.ball z r →
    ∀ w : ℂ, dist w c = R → φ w = 0

/-- D8.3-prototype, pp.142–143, actual selected measurements. This is an
obligation on the fixed experiment from measuredPrototype; measurability,
positive finite EL and vanishing fallback probability are CONCLUSIONS.
from: P5.9, P5.16, P5.18, P6.1, T7.17, L7.18, D7.3, U8.2-localclass. -/
def D8_3_prototype_realized {Ω : Type} [MeasurableSpace Ω] (p : Prototype Ω) : Prop :=
  IsProbabilityMeasure p.law ∧
  (∀ j, Measurable (p.measurement j) ∧
    ∀ᵐ ω ∂p.law, 0 < p.measurement j ω ∧ p.measurement j ω < ∞) ∧
  Tendsto (fun j => p.law {ω | ¬∃ k, p.comparison j ω k}) atTop (𝓝 0)

/-- D8.3-prototype, p.142. A nonzero sigma-finite source admits an equivalent
finite positive weighting; no normalization theorem is assumed in the constructor.
from: X-Measure. -/
def D8_3_prototype_weight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ], μ ≠ 0 →
    ∃ w : Ω → ℝ≥0∞, Measurable w ∧ (∀ ω, 0 < w ω ∧ w ω < ∞) ∧
      0 < ∫⁻ ω, w ω ∂μ ∧ (∫⁻ ω, w ω ∂μ) < ∞

/-- E8.1, p.145, elementary extended-order equivalence used by its glue lemma.
from: order completeness; no probability hypothesis. -/
def U8_5_scale_equivalence : Prop :=
  ∀ b : ℕ → ℝ, PositiveLowerScale b ↔
    0 < Filter.liminf (fun j => ENNReal.ofReal (b j)) atTop
end CriticalFK.S15
