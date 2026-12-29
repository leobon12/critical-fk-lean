import CriticalFK.S11DefsFamilies
import CriticalFK.S11StatementsProtectionRepair

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S11

/-- U6.sourcePools-geometric, pp. 101–102. Couple actual S04 boundary
samples on the canonical S10 callers; preserve full independent individual
marginals, and share complete internal callers. No scalar Gaussian law is
asserted conditional on the whole array. from: P6.11, L4.5, P5.7,
U6.sourcePools (the arbitrary-measure mixture computation). -/
def U6_sourcePools_geometric : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, LocallyCoupledEndpoints d w K V U

/-- U6.targetIntervals, p. 107. Each used interior anchor has one open
target interval modulo length-null ends. A SINGLE finite list classifies all
anchors' intervals jointly; local ends are actual occurrences, exterior ends
only gap/order tags. from: L6.5, L6.12, P6.13, P6.11, U6.sourcePools.
Repair G3: no product of choices independently indexed by targets.
Repair: the records are compared by `SameIntervalRecord`, and the
clauses hold for all callers which cross the margin window W, not only U. -/
def U6_targetIntervals : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, LocallyCoupledEndpoints d w K V U ∧
      ∃ W : Window, Margin V W U ∧
      ∃ anchors : List DirectedPortion, ∃ cuts : ℕ → ℕ → List ℂ,
      ∃ records : List (JointIntervalRecord Sph),
        AnchorsComplete d w K V U anchors ∧
        (∀ s n, crossingRelevant d w s n K W → ∃ T ∈ records, SameIntervalRecord w s n V
          (jointIntervalRecord d w s n (pt '' K) V U anchors (cuts s n)) T) ∧
        (∀ s n a, Present d w.1 s n → a ∈ anchors →
          (∃ j, UsesAnchor (fanPortion d w s n (targetPoint w s n j)) a) →
          ∃ I, anchorInterval d w s n a = some I ∧ AnchorIntervalSpec d w s n a I) ∧
        ∀ s n j, crossingRelevant d w s n K W →
          ∀ t u, IsPassage (pt '' K) (onSphere V)
            (fanPortion d w s n (targetPoint w s n j)) t u →
            ∃ b ∈ anchors, Traverses (fanPortion d w s n (targetPoint w s n j)) b t u

/-- P6.14 finite-list clause, pp. 106–107. One alternative specifies the
WHOLE local family: crossing callers, all local targets, external anchored
sequences, exact common prefixes and the shared infinite internal subtrees.
from: P6.11, L6.12, P6.13, U6.sourcePools, U6.targetIntervals, U6.localVersions. -/
def P6_14_finite : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
    ∃ V : Window, K ⊆ points V ∧ closure (points V) ⊆ points U ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, LocallyCoupledEndpoints d w K V U ∧ FiniteTargetFamilies d w K V U

/-- P6.14 order clause, pp. 106–107. Reordering dense target tests changes
neither an unranked local traversal tree nor its prefixes. Uses no uncountable
intersection of exceptional sets. from: L6.5, U6.targetIntervals, P6.13. -/
def P6_14_order : Prop :=
  ∀ (d : DepthReader) (K : Set ℂ) (V U : Window)
    (w : ComparisonSample) (e : ℕ → ℕ → Equiv.Perm ℕ),
    let w' : ComparisonSample := (w.1, fun s n =>
      ((w.2 s n).1, (w.2 s n).2 ∘ e s n))
    ∀ s n anchors,
      let a := targetReadout d w s n (pt '' K) V U anchors
      let b := targetReadout d w' s n (pt '' K) V U anchors
      a.portions = b.portions ∧ a.commonPrefix = b.commonPrefix ∧
      a.exteriorPortions = b.exteriorPortions ∧ a.branchGrouping = b.branchGrouping

/-- P6.14 refinement clause, p. 107. Countably many ordinary enlarged or
reordered test lists have the same local unranked tree, including anchor
prefixes. Each refinement retains its correct individual endpoint law. Anchors are
interior markers: a portion which ends at a newly added target is used by the new test
list only, so for it the prefixes differ. The observation windows are countably many and
chosen before the sample: for a window chosen afterwards, which misses one new target
only, the two sets of exterior portions differ.
from: L6.5, U6.targetIntervals, P6.13, U6.localVersions. -/
def P6_14_refinement : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ K U p q P, ComparisonLaw d K U p q P →
  ∀ R : Measure (ComparisonSample × (ℕ → EndpointArray)),
    IsProbabilityMeasure R → FreshEndpointCoupling P (R.map Prod.fst) →
    (∀ j, FreshEndpointCoupling P (R.map (fun w => (w.1.1, w.2 j)))) →
    ∀ buffers : ℕ → Window,
    ∀ᵐ w ∂ R, ∀ j, TargetRefinement w.1 (w.2 j) →
      ∀ i s n anchors, Present d w.1.1 s n →
        (∀ a ∈ anchors, IsInteriorMarker (callerRegion w.1 s n) a) →
        let V := buffers i
        let a := targetReadout d w.1 s n (pt '' K) V U anchors
        let b := targetReadout d (w.1.1, w.2 j) s n (pt '' K) V U anchors
        a.portions = b.portions ∧ a.commonPrefix = b.commonPrefix ∧
          a.exteriorPortions = b.exteriorPortions ∧ a.anchorPrefix = b.anchorPrefix

/-- P6.14 finite-cover clause, pp. 106–107. The entire finite tuple of
chart records is selected ONCE per extension. The union observation also
records chronological order and shared prefixes across charts. Each chart has its
margin window.
from: L6.12, P6.13, U6.targetIntervals, U6.sourcePools. -/
def P6_14_cover : Prop :=
  ∀ d : DepthReader, IsGraphDepth d → ∀ (m : ℕ) (K : Fin m → Set ℂ)
    (U : Window) (p q : Sph) (P : Measure ComparisonBase),
    (∀ i, IsCompact (K i)) → ComparisonLaw d (⋃ i, K i) U p q P →
    ∃ V : Fin m → Window, (∀ i, K i ⊆ points (V i) ∧ closure (points (V i)) ⊆ points U) ∧
    ∃ Q : Measure ComparisonSample, IsProbabilityMeasure Q ∧ FreshEndpointCoupling P Q ∧
      ∀ᵐ w ∂Q, ∃ A : Fin m → List DirectedPortion,
        ∃ origins : Fin m → ℕ → DepthOrigins,
        ∃ alternatives : List (Fin m → TargetFamilyPattern), ∃ W : Fin m → Window,
          (∀ i, Margin (V i) (W i) U) ∧
          (∀ i, ValidDepthOrigins (K i) U (origins i)) ∧
          (∀ i, AnchorsComplete d w (K i) (V i) U (A i)) ∧
          (∀ s, ∃ R ∈ alternatives, ∀ i,
            RealizesTargetFamily d w (K i) (V i) (W i) (A i) (origins i) (R i) s) ∧
          ∃ V' : Window, (⋃ i, K i) ⊆ points V' ∧ closure (points V') ⊆ points U ∧
            FiniteTargetFamilies d w (⋃ i, K i) V' U

/-- P6.14, pp. 106–107. Simultaneous target order and finite whole-family
alternatives, not pointwise target finiteness. from: P6.11, L6.12, P6.13,
U6.sourcePools, U6.targetIntervals, U6.localVersions. -/
def P6_14 : Prop := P6_14_finite ∧ P6_14_order ∧ P6_14_refinement ∧ P6_14_cover

end CriticalFK.S11
