import CriticalFK.S09DefsTours
import CriticalFK.S09StatementsSpatial

noncomputable section
open Set Filter Topology
namespace CriticalFK.S09

/-- U5.16c, p.82: the entire relative-order tour matching survives uniform
homeomorphism promotion, including both perimeter labels and the uniform
absence of extras. The arbitrary source-tour formulation is deterministic.
from: U5_16a, L5_8, L5_10, E5_3, L5_15. -/
def TourPromotion : Prop :=
  ∀ (x : ℕ → FiniteSample) (y : SphereSample)
    (G : ∀ n, C(Source (x n), ST3.Sphere))
    (H : ∀ n, Source (x n) ≃ₜ ST3.Sphere),
    RawFullLoopComparison x y G →
    F06.UniformlyNear (fun n a => H n a) (fun n a => G n a) →
    FullLoopComparison x y H

/-- Recognition of ALL tours from fixed-ring matching and the null family
of child/terminal/deep cells. Finite address capture prevents an adversarial
unmatched loop from remaining in a large cell. Multiplicity is explicit.
from: U5_16a, L5_8, L5_10, L5_11, finite address extraction. -/
def RingTourRecognition : Prop :=
  ∀ (x : ℕ → FiniteSample) (y : SphereSample)
    (G : ∀ n, C(Source (x n), ST3.Sphere))
    (χ : ∀ n, SourceLoop (x n) → C(ST3.LoopCircle, Source (x n)))
    (m : ∀ n, ST3.Occurrence y.1.2 → Option (SourceLoop (x n)))
    (C : ℕ → Set ST3.Sphere) (address : ∀ n, SourceLoop (x n) → ℕ) (err : ℕ → ℝ),
    (∀ n i, Function.Injective (χ n i) ∧ Set.range (χ n i) =
      ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
        (ST1.representative (x n).2.1).2 i) →
    (∀ n i j c, m n i = some c → m n j = some c → i = j) →
    (∀ i : ST3.Occurrence y.1.2, ∀ ε > 0, ∀ᶠ n in atTop, ∃ c, m n i = some c ∧
      ST3.dLoop (ST3.loopOf ((G n).comp (χ n c))) (ST3.occurrenceLoop i) < ε ∧
      |(S03.bluePerimeter (ST1.representative (x n).2.1) c : ℝ) / S03.B (x n).1 -
        intrinsicLength y.1.1 (ST3.occurrenceLoop i)| < ε ∧
      |(S03.redPerimeter (ST1.representative (x n).2.1) c : ℝ) / S03.B (x n).1 -
        intrinsicLength y.1.1 (ST3.occurrenceLoop i)| < ε) →
    (∀ ε > 0, {a | ε ≤ Metric.diam (C a)}.Finite) →
    (∀ n, 0 ≤ err n) → Tendsto err atTop (𝓝 0) →
    (∀ n c t, ∃ z ∈ C (address n c), dist (G n (χ n c t)) z ≤ err n) →
    (∀ K : Finset ℕ, ∃ J : Finset (ST3.Occurrence y.1.2), ∀ᶠ n in atTop,
      ∀ c, address n c ∈ K → ∃ i ∈ J, m n i = some c) →
    RawFullLoopComparison x y G

/-- U5.16c, p.82: fixed tours and no extras, followed by homeomorphism
promotion. from: RingTourRecognition, TourPromotion. -/
def U5_16c : Prop := RingTourRecognition ∧ TourPromotion

/-- Fixed-ring and remaining-cell hypotheses of the paper's CLE routing.
The full collection matching is absent here: it is the conclusion of
RingTourRecognition. Arbitrary unseen loops need finite address capture. -/
def TourRoutingInput {x : ℕ → FiniteSample} {y : SphereSample}
    (G : ∀ n, C(Source (x n), ST3.Sphere)) (r : TourRouting x y) : Prop :=
  (∀ n i, Function.Injective (r.tour n i) ∧ Set.range (r.tour n i) =
    ST1.interfaceTrace (ST1.representative (x n).2.1).1.val
      (ST1.representative (x n).2.1).2 i) ∧
  (∀ n i j c, r.matchLoop n i = some c → r.matchLoop n j = some c → i = j) ∧
  (∀ i : ST3.Occurrence y.1.2, ∀ ε > 0, ∀ᶠ n in atTop, ∃ c,
    r.matchLoop n i = some c ∧
    ST3.dLoop (ST3.loopOf ((G n).comp (r.tour n c))) (ST3.occurrenceLoop i) < ε ∧
    |(S03.bluePerimeter (ST1.representative (x n).2.1) c : ℝ) / S03.B (x n).1 -
      intrinsicLength y.1.1 (ST3.occurrenceLoop i)| < ε ∧
    |(S03.redPerimeter (ST1.representative (x n).2.1) c : ℝ) / S03.B (x n).1 -
      intrinsicLength y.1.1 (ST3.occurrenceLoop i)| < ε) ∧
  (∀ ε > 0, {a | ε ≤ Metric.diam (r.cell a)}.Finite) ∧
  (∀ n, 0 ≤ r.error n) ∧ Tendsto r.error atTop (𝓝 0) ∧
  (∀ n c t, ∃ z ∈ r.cell (r.address n c), dist (G n (r.tour n c t)) z ≤ r.error n) ∧
  ∀ K : Finset ℕ, ∃ J : Finset (ST3.Occurrence y.1.2), ∀ᶠ n in atTop,
    ∀ c, r.address n c ∈ K → ∃ i ∈ J, r.matchLoop n i = some c

/-- P5.16, pp.79–82: general filled-contour spatial comparison, together
with the complete-tour promotion when the routing carries all CLE loops.
from: SpatialPlacement, U5_16c (and L5_11 for compatible routes). -/
def P5_16 : Prop :=
  ∀ (x : ℕ → FiniteSample) (p : ComparisonPresentation x), PresentationInput p →
    ∃ H : ∀ n, Source (x n) ≃ₜ ST3.Sphere,
      (∀ n, PositivePlacement (x n) (H n)) ∧
      F06.UniformlyNear (fun n a => H n a) (comparisonMaps p) ∧
      placedFlagMesh x H ∧ SpatialComparison p.data (fun n a => H n a) ∧
      ∀ (y : SphereSample) (G : ∀ n, C(Source (x n), ST3.Sphere)),
        (∀ n a, G n a = comparisonMaps p n a) →
        ∀ r : TourRouting x y, TourRoutingInput G r → FullLoopComparison x y H

end CriticalFK.S09
