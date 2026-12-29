import CriticalFK.S05Statements3
import CriticalFK.S05DefsAccess

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S05

/-- General deterministic continuous-extension step, p.44. A compact initial
trace attached to the original circle gives locally connected complementary
boundaries. No boundary injectivity is claimed.
from: Carathéodory extension for locally connected boundaries. -/
def ClosureFromTrace : Prop :=
  ∀ η : C(unitInterval, ℂ), η 0 ∈ S04.boundaryCircle →
  (∀ u, η u ∈ Metric.closedBall 0 1) → ∀ U : Set ℂ,
  IsComp (IGBlueprint.D \ range η) U →
  ∀ f : ℂ → ℂ, IsComponentChart U f →
    ContinuousOn (radialExtension f) (Metric.closedBall 0 1) ∧
    radialExtension f '' Metric.closedBall 0 1 = closure U

/-- U4.5-closure, p.44. All counted post-state and child maps extend to the
prime-end closed disk, including their maps in earlier post-state charts.
from: U4_4_exploration, U4_4_restart; ClosureFromTrace. -/
def U4_5_closure : Prop := ClosureFromTrace ∧ AEStack ClosureProperty

/-- U4.5-avoid, p.45. The CPI is the two-force SLE with κ'=16/κ and
ρ=κ'/2−3. The exact dimension formula is asserted ONLY for the one-force
comparison. Local transfer gives zero measure and fixed-point avoidance for
the two-force trunk, including arbitrary independent sampled endpoints.
from: U4_4_exploration, U4_4_restart; X-MSW-percolations, X-MillerWu. -/
def U4_5_avoid : Prop :=
  ∀ γ : ℝ, Subcritical γ →
  (branchLaw (kappa γ)).map trunkCurve =
    IGBlueprint.adjLaw (dualKappa γ) (trunkWeight γ) (trunkWeight γ) ∧
  (∀ᵐ c ∂IGBlueprint.chordal (dualKappa γ) (Word.one .right 0 (trunkWeight γ)),
    dimH (c.realTrace ∩ Ioi (0 : ℝ)) =
      ENNReal.ofReal (1 - (trunkWeight γ + 2) *
        (trunkWeight γ + 4 - dualKappa γ / 2) / dualKappa γ)) ∧
  1 - (trunkWeight γ + 2) * (trunkWeight γ + 4 - dualKappa γ / 2) /
    dualKappa γ = 1 / 2 + 1 / dualKappa γ ∧
  1 / 2 + 1 / dualKappa γ < 1 ∧
  (∀ᵐ g ∂branchLaw (kappa γ), volume (boundaryHits g) = 0 ∧
    interior (boundaryHits g) = ∅) ∧
  (∀ x : ℝ, x ≠ 0 → (branchLaw (kappa γ)) {g | ∃ t, g.trunk t = (x : ℂ)} = 0) ∧
  (∀ ν : Measure ℝ, IsProbabilityMeasure ν → ν {0} = 0 →
    (ν.prod (branchLaw (kappa γ))) {p | ∃ t, p.2.trunk t = (p.1 : ℂ)} = 0) ∧
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (G : ℕ → Ω → Geometry),
    (∀ n, AEMeasurable (G n) P ∧ P.map (G n) = branchLaw (kappa γ)) →
    ∀ᵐ ω ∂P, ∀ n, volume (boundaryHits (G n ω)) = 0 ∧
      interior (boundaryHits (G n ω)) = ∅

/-- U4.5-access, pp.45,47. At fresh contact the specified old-arc collar has
one relevant access in its component. A fresh terminal tip has one pre-loop
access; these are separate deterministic obligations. Arbitrary slit points
or arbitrary connected hulls are not covered.
from: U4_5_closure, U4_4_exploration. -/
def U4_5_access : Prop :=
  (∀ H : FreshBoundaryContact, ∀ U : Set ℂ,
    IsComp (IGBlueprint.D \ (H.trace '' Icc 0 H.contact)) U →
    (∃ ε : ℝ, 0 < ε ∧ ∀ x : unitInterval, 0 < x.val → x.val < ε →
      ∃ δ : ℝ, 0 < δ ∧
      ∀ r ∈ Ioo (max 0 (1 - δ)) 1, (r : ℂ) * H.arc x ∈ U) →
    ∀ f : ℂ → ℂ, IsComponentChart U f →
      (𝓝[contactCollar H U] ((0 : ℝ), (1 : ℝ))).NeBot ∧
      ∃! p, freshAccess H U f p ∧ radialExtension f p = H.trace H.contact) ∧
  (∀ η : C(unitInterval, ℂ), η 0 ∈ S04.boundaryCircle →
    η 1 ∈ IGBlueprint.D → (∀ u, η u ∈ Metric.closedBall 0 1) →
    (∀ u, u < 1 → η u ≠ η 1) → ∀ U : Set ℂ,
    IsComp (IGBlueprint.D \ range η) U → η 1 ∈ frontier U →
    ∀ f : ℂ → ℂ, IsComponentChart U f →
      ∃! p, p ∈ S04.boundaryCircle ∧ radialExtension f p = η 1) ∧
  ∀ U : Set ℂ, ∀ f : ℂ → ℂ, IsComponentChart U f →
    ContinuousOn (radialExtension f) (Metric.closedBall 0 1) →
    ∀ a b : ℝ, a < b → b - a < 1 →
      ¬ ∃ p, ∀ t ∈ Ioo a b, radialExtension f (S04.circleFrom 1 t) = p

/-- U4.5-seam, pp.46–47. Interior and exterior boundary chaos agree as
measures on EVERY compact open-loop subarc, in the same deterministic units.
Pinch atoms vanish. The random continuous correction and stopped force-drift
comparison are proof obligations, not assumed zipper hypotheses. All subarcs at
once: said on the sample space, not on records.
from: P4_6, L4_7, S04.L4_5, U4_4_exploration; X-Zipper, X-DMS. -/
def U4_5_seam : Prop :=
  ∀ γ : ℝ, Subcritical γ → ∀ᵐ z ∂volume.restrict positiveSplits,
    ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)),
      let e : E := pinchRun γ p.1 p.2
      SeamEquality e ∧
      ∀ n c, e.offspring n = some c → c.positive = true → Survives e c.time →
        (∀ p, c.boundary {p} = 0) ∧
        ∀ b, e.remaining c.time = some b → ∀ p, b.boundary {p} = 0

/-- L4.8a, pp.44–46. A strict completed-graph buffer protects an entire
prefix, including its actual prime-side access, parametrization and measure.
The starting family is countable; the labels are unrestricted real labels.
from: S04.L4_5, L4_7, U4_5_avoid, U4_5_access, U4_4_stable. -/
def L4_8a : Prop := AEStack PrefixInheritance

/-- L4.8b, pp.44–47. Positive apertures insert the full exterior-oriented
loop; negative apertures use post-value subtraction and compare only strictly
transmitted earlier portions. Each child's own endpoints map to its root;
no roots of different apertures are identified.
from: P4_6, L4_7, L4_8a, U4_5_access, U4_5_seam, U4_4_halfplane. -/
def L4_8b : Prop := AEStack ApertureInheritance

/-- U4.5-horizontal, pp.44–45,47. Positive-to-negative strict interior
horizontal matches give actual equality, with the access inherited from the
post-positive frontier. Prefix matches are already in the two preceding
clauses. There is no equality-level converse or cross-side assertion.
from: L4_8a, L4_8b. -/
def U4_5_horizontal : Prop := AEStack (fun e _ => HorizontalMatches e)

/-- L4.8, pp.44–47. One probability-one event contains closure, protected
prefixes, oriented apertures and horizontal matches for both sides and every
label in each chosen countable state family.
from: U4_5_closure, L4_8a, L4_8b, U4_5_horizontal. -/
def L4_8 : Prop := AEStack StackRule

end CriticalFK.S05
