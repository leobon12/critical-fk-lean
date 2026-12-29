import CriticalFK.S12DefsRetention

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

/-- D7.5, pp.111–112. A valid finite chart has positive-duration sweeps,
interior fresh fractions/cuts, ordered common prefixes and unswept terminals.
Its free coordinate list has no duplicate creation. Actual slot admissibility
is evaluated by S08, separately from these schedule conditions.
from: D7.1, L7.2, E5.1, P5.11. -/
def D7_5 (H : Mosaic) : Prop :=
  H.Interior ∧ H.Ordered ∧ H.NoTerminalReuse ∧ H.coordinates.first.Nodup

/-- U7.5a, pp.111–112. Fresh marking and bounded ordered counting kernels
transfer jointly with arbitrary additional readouts. The integrated tests are
continuous off a null set; this is the precise J1 matching/continuity-localization
condition. Count kernels can have nonunit mass and preserve multiplicity.
from: D7.5, L7.2, L5.10, P5.11, X-LevyCounting. -/
def U7_5a : Prop :=
  ∀ (T R M : Type*) [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace M]
    [MetricSpace T] [MetricSpace R] [MetricSpace M]
    [BorelSpace T] [BorelSpace R] [BorelSpace M]
    [SecondCountableTopology T] [SecondCountableTopology R] [SecondCountableTopology M],
  ∀ (μ : ℕ → Measure (T × R)) (ν : Measure (T × R)) (κ : Kernel T M),
    (∀ n, IsProbabilityMeasure (μ n)) → IsProbabilityMeasure ν →
    WeakLimit μ ν →
    (∃ C : ℝ≥0, ∀ t, κ t univ ≤ C) →
    (∀ f : ((T × R) × M) → ℝ, Continuous f → Bornology.IsBounded (range f) →
      ∀ᵐ tr ∂ν, ContinuousAt (fun x : T × R => ∫ m, f (x, m) ∂κ x.1) tr) →
    WeakLimit (fun n => conditionalRealization (μ n) κ) (conditionalRealization ν κ) ∧
    ConditionalProductIdentity ν κ (conditionalRealization ν κ) ∧
    (0 < conditionalRealization ν κ univ →
      WeakLimit (fun n => normalizeRestriction (conditionalRealization (μ n) κ) univ)
        (normalizeRestriction (conditionalRealization ν κ) univ))

/-- L7.6 retention part, p.112. A finite positive-support choice retains every
needed piece and full incidence star wholly in its disjoint private buffer.
There is no deterministic bound on the number of operations or support mass.
from: D7.5, L7.2, U7.3a, P5.16, P6.7, L6.8. -/
def L7_6_retention {Ω M X : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [TopologicalSpace X] {B : ℕ} (e : RetentionExperiment Ω M X B)
    (b : PrivateBuffers B X) : Prop :=
  b.Separated → ∀ᵐ ω ∂e.law, ∃ h : ℕ, ∃ A : Set M,
    MeasurableSet A ∧ positiveChartSupport (e.marks ω h) A ∧
    A ⊆ e.admissible ω h ∧ ∀ m ∈ A, (e.retention ω h m).Complete b

/-- L7.6 reservoir part, p.112. Reserve an unobserved positive-area terminal
inside a nonempty open region left by the tests. Repair: separation alone does
not imply that an unobserved region remains when the whole surface is tested.
from: D7.5, L7.2, P5.18, P6.7, L6.8. -/
def L7_6_reservoir {Ω M X : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [TopologicalSpace X] {B : ℕ} (e : RetentionExperiment Ω M X B)
    (b : PrivateBuffers B X) : Prop :=
  b.Separated → ∀ᵐ ω ∂e.law, ∀ U : Set X, IsOpen U → U.Nonempty →
    U ⊆ e.unobserved ω → (∀ j, Disjoint U (b.protection j)) →
    ∃ h : ℕ, ∃ A : Set M,
      MeasurableSet A ∧ positiveChartSupport (e.marks ω h) A ∧
      A ⊆ e.admissible ω h ∧ ∀ m ∈ A,
        (e.retention ω h m).Complete b ∧ (e.retention ω h m).Reservoir U

/-- L7.6, p.112. Separated retention and an optional nuisance reservoir.
from: L7.6-retention, L7.6-reservoir. -/
def L7_6 {Ω M X : Type*} [MeasurableSpace Ω] [MeasurableSpace M]
    [TopologicalSpace X] {B : ℕ} (e : RetentionExperiment Ω M X B)
    (b : PrivateBuffers B X) : Prop := L7_6_retention e b ∧ L7_6_reservoir e b

/-- U7.6a prefix-offset part, p.112. Adding unused deeper prefixes to a fully
successful sweep changes no exposed operation; both side lists are preserved.
The full-success condition excludes extending a word beyond target absorption.
from: E3.3, L5.10, P5.16. -/
def U7_6a_offsets : Prop :=
  ∀ (b : S08.SlotFrame) (w : List S08.SlotInstruction) (L R : List ℕ),
    (S08.exploreSlots b w).length = w.length + 1 →
    let extend := fun f : S08.SlotFrame => {f with left := L ++ f.left, right := R ++ f.right}
    S08.exploreSlots (extend b) w = (S08.exploreSlots b w).map extend

/-- U7.6a prefix-minimum part, p.112. Every ordinary prefix below all raw
side minima is transported unchanged throughout the exact word.
from: E3.3, L5.10. -/
def U7_6a_prefixes : Prop :=
  ∀ (b : S08.SlotFrame) (w : List S08.SlotInstruction) (s : F14.Side) (h : ℕ),
    (∀ f ∈ S08.exploreSlots b w, h ≤ (f.sideList s).length) →
    ∀ f ∈ S08.exploreSlots b w, (f.sideList s).take h = (b.sideList s).take h

/-- U7.6a, p.112. Raw pieces and consumed-slot reverse pairings reconstruct
the actual occurrence equivalence, including raw-word active pass-throughs.
The assembly supplied here is the actual map's assembly, not arbitrary relations.
from: D7.5, E3.3, L5.10, P5.16. -/
def U7_6a {Flag : Type*} (a : IncidenceAssembly Flag) : Prop :=
  a.Exact ∧ U7_6a_offsets ∧ U7_6a_prefixes

/-- D7.7, pp.112–113. Chronological coordinates keep each outer size,
negative count, fresh mark, and BOTH sweep changes. Discrepancies remain exact.
This is a coordinate-extraction identity, not statistical independence.
from: D7.5, U7.6a, E5.1. -/
def D7_7 (s : CoordinateSchema) (firstValue : CoordinateKey → ℤ)
    (outer inner : Fin s.chunks → ℤ)
    (coordinates : SlotCoordinates s) : Prop :=
  s.first.Nodup ∧
  (∀ i : Fin s.first.length, coordinates.Y i = firstValue (s.first[i])) ∧
  (∀ a : Fin s.chunks, CoordinateKey.outer a ∈ s.first ∧
    firstValue (.outer a) = outer a) ∧
  (∀ a, coordinates.e a = inner a - outer a) ∧
  (∀ i : Fin s.sweeps, CoordinateKey.sweepLeft i ∈ s.first ∧
    CoordinateKey.sweepRight i ∈ s.first) ∧
  ∀ a, innerCount (outer a) (coordinates.e a) = inner a

end CriticalFK.S12
