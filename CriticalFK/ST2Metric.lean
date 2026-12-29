import CriticalFK.ST2Coordinates
import SupercriticalLQGUniqueness.Frozen.IsStrongLQGMetric
import SupercriticalLQGUniqueness.Frozen.IsLFPPExponent
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.ST2

abbrev DGMetric := LQGMetric.DistC → SupercriticalLQGUniqueness.LSCMetric
abbrev SphereDistance := C(Sphere × Sphere, ℝ)
instance : MeasurableSpace SphereDistance := borel SphereDistance
instance : BorelSpace SphereDistance := ⟨rfl⟩

/-- Exactly the local measurable rule supplied by DG axiom II. -/
def DGLocalRule (D : DGMetric) (U : Window)
    (F : Fld U → U × U → ℝ≥0∞) : Prop :=
  Measurable F ∧
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → LQGMetric.DistC), LQGMetric.IsGFFPlusCont h P →
    ∀ᵐ ω ∂P, (D (h ω)).internal (U : Set ℂ) = F (LQGMetric.restrictTo U (h ω))

def dgLocal (D : DGMetric) (U : Window) : Fld U → U × U → ℝ≥0∞ :=
  Classical.epsilon (DGLocalRule D U)

abbrev RationalDisk := ℚ × ℚ × ℚ
def diskCenter (r : RationalDisk) : ℂ := (r.1 : ℝ) + (r.2.1 : ℝ) * Complex.I
def diskWindow (r : RationalDisk) : Window :=
  ⟨Metric.ball (diskCenter r) (r.2.2 : ℝ), Metric.isOpen_ball⟩

def AdmissibleDisk (r : RationalDisk) : Prop :=
  0 < r.2.2 ∧ pt '' Metric.closedBall (diskCenter r) (r.2.2 : ℝ) ⊆ punctured

/-- Countably many fixed charts; local versions can therefore be used on one common event. -/
def LocalStep (D : DGMetric) (H : HMinusOne) (x y : Sphere) (a : ℝ≥0∞) : Prop :=
  ∃ r : RationalDisk, AdmissibleDisk r ∧
    ∃ u v : diskWindow r, pt u = x ∧ pt v = y ∧
      a = dgLocal D (diskWindow r)
        (restrictField (diskWindow r) (localField 2 H)) (u, v)

/-- Gluing local internal length metrics: infimum of finite chains of local segments. -/
def intrinsicDistance (D : DGMetric) (H : HMinusOne) (x y : Sphere) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (v : ℕ → Sphere) (a : ℕ → ℝ≥0∞)
    (_ : v 0 = x) (_ : v n = y) (_ : ∀ i < n, LocalStep D H (v i) (v (i + 1)) (a i)),
      ∑ i ∈ Finset.range n, a i

def curveLength (d : SphereDistance) (p : C(unitInterval, Sphere)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : ℕ → unitInterval) (_ : Monotone t) (_ : t 0 = 0) (_ : t n = 1),
    ∑ i ∈ Finset.range n, ENNReal.ofReal (d (p (t i), p (t (i + 1))))

def internalDistance (d : SphereDistance) (A : Set Sphere) (x y : Sphere) : ℝ≥0∞ :=
  ⨅ (p : C(unitInterval, Sphere)) (_ : p 0 = x) (_ : p 1 = y)
    (_ : ∀ t, p t ∈ A), curveLength d p

/-- An actual isometry from the metric completion, agreeing with the original inclusion.
Since the dense subspace is literally S² minus {0,1,∞}, exactly these points are added.
The metric's topology is required to equal the already fixed usual sphere topology. -/
def CompletionAddsMarks (d : SphereDistance) : Prop :=
  ∃ m : MetricSpace Sphere,
    m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Sphere) ∧
    (∀ x y : Sphere, m.dist x y = d (x, y)) ∧
    letI : MetricSpace Sphere := m
    ∃ e : UniformSpace.Completion {x : Sphere // x ∈ punctured} ≃ᵢ Sphere,
      ∀ x : {x : Sphere // x ∈ punctured},
        e (x : UniformSpace.Completion {x : Sphere // x ∈ punctured}) = x.1

def IsCriticalDG (ξ : Ioi (0 : ℝ)) (D : DGMetric) : Prop :=
  SupercriticalLQGUniqueness.IsLFPPExponent ξ 2 ∧
  SupercriticalLQGUniqueness.IsStrongLQGMetric ξ 2 D

/-- Uniform/Borel continuous distance functions; all distances are finite real numbers. -/
structure MetricRealization (P : Law) (D : DGMetric)
    (M : HMinusOne → SphereDistance) : Prop where
  measurable_metric : Measurable M
  completion : ∀ᵐ s ∂(P : Measure State), CompletionAddsMarks (M s.1)
  intrinsic : ∀ᵐ s ∂(P : Measure State), ∀ x ∈ punctured, ∀ y ∈ punctured,
    ENNReal.ofReal (M s.1 (x, y)) = intrinsicDistance D s.1 x y
  length : ∀ᵐ s ∂(P : Measure State), ∀ x ∈ punctured, ∀ y ∈ punctured,
    intrinsicDistance D s.1 x y = internalDistance (M s.1) punctured x y
  chart_metrics : ∀ (f : Sphere ≃ₜ Sphere), IsMobius f → ∀ U : Window,
    (f ∘ pt) '' (U : Set ℂ) ⊆ punctured →
    ∀ᵐ s ∂(P : Measure State), ∀ u v : U,
      internalDistance (M s.1) ((f ∘ pt) '' (U : Set ℂ)) (f (pt u)) (f (pt v)) =
        dgLocal D U (restrictField U (localField 2 (recoordinate 2 s.1 f))) (u, v)
  coordinate_rule : ∀ (f : Sphere ≃ₜ Sphere), IsMobius f →
    ∀ᵐ s ∂(P : Measure State), ∀ x y : Sphere,
      M (recoordinate 2 s.1 f) (x, y) = M s.1 (f x, f y)
  resampled_coordinate_rule : ∀ᵐ sp ∂stateAndMarks P, ∀ x y : Sphere,
    M (resampledState sp.1 sp.2).1 (x, y) =
      M sp.1.1 (normalizingMap sp.2 x, normalizingMap sp.2 y)

end CriticalFK.ST2
