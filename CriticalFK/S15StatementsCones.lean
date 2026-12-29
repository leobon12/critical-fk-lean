import CriticalFK.S15StatementsEL
import CriticalFK.S15DefsFlag

noncomputable section
open Set MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S15

/-- U8.1-conformal, p.138. Cone vertices have zero genuine arclength even for
paths that pause or return infinitely often. No derivative-clock convention is
used. This permits finite cone-chart exceptional sets to be removed.
from: D8.1-EL; one-dimensional Hausdorff measure of a finite set is zero. -/
def U8_1_conformal_vertices : Prop :=
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (F : Set X), F.Finite → ∀ γ : Curve X, arcMeasure γ F = 0

/-- U8.1-conformal, p.138. A conformal background factor may vanish or diverge
at finitely many cone vertices. Length and area change together off those points;
the finite exceptional set has zero background area. This is the extended-cone
version of weightedEL, needed for the actual flag quotient charts.
from: U8.1-conformal_vertices, U8.1-conformal. -/
def U8_1_conformal_cones : Prop :=
  ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : Measure X) (F : Set X) (w : X → ℝ≥0∞),
    F.Finite → A F = 0 → Measurable w →
    (∀ x ∉ F, 0 < w x ∧ w x < ∞) →
    ∀ Γ : Set (Curve X), weightedEL A w Γ = extremalLength A Γ

end CriticalFK.S15
