import CriticalFK.S12DefsProjections
import CriticalFK.F07

noncomputable section
open MeasureTheory Filter Set CriticalFK.F07
open scoped ENNReal NNReal Topology Classical BigOperators
namespace CriticalFK.S12

/-- U7.11a, pp.116–117. Generic paired boundary-count atoms generate ALL
integer first-scale coordinates, have single-patch projected support, and have
bounded projected counts depending only on local complexity. No positivity of
the varied coordinates or realizable discrete surgery is asserted.
from: D7.7, E7.1, U7.9a, P5.3, L5.10, X-CauchyRecords,
X-LevyCounting, X-LevyReversal. -/
def U7_11a {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∃ bound : ℕ → ℕ, ∀ h, ∀ᵐ ω ∂e.law h,
    Submodule.span ℤ (e.generators h ω) = ⊤ ∧
    (∀ g ∈ e.generators h ω, SinglePatch ((e.projection h ω).M g)) ∧
    ∀ b, e.dim h b ≤ (e.projection h ω).complexity b ∧
      ((e.projection h ω).localColumns b).card ≤ (e.projection h ω).complexity b ∧
      ∀ g ∈ e.generators h ω,
        (e.projection h ω).M g b ∈ intBox (e.dim h b)
          (bound ((e.projection h ω).complexity b))

/-- U7.11a retained-row part, p.118. Retained outer sizes and both sweep
changes are free INTEGER coordinates, once per retained key. This is stronger
than full real rank and is not inferred from it.
from: D7.7, E7.1, U7.11a. -/
def U7_11a_first {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂e.law h, ∀ b z, ∃ y,
    e.firstProjection h ω b ((e.projection h ω).M y b) = z

/-- U7.11b, p.118. Every remote column is zero in the local image quotient;
every local column has a representative uniformly bounded by local complexity.
This is an exact integer assertion, including discrepancy residues.
from: E7.1, U7.11a. -/
def U7_11b {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∃ bound : ℕ → ℕ, ∀ h, ∀ᵐ ω ∂e.law h, ∀ b a,
    (a ∉ (e.projection h ω).localColumns b →
      (e.projection h ω).column a b ∈ (e.projection h ω).lattice b) ∧
    (a ∈ (e.projection h ω).localColumns b →
      ∃ v ∈ intBox (e.dim h b) (bound ((e.projection h ω).complexity b)),
        (e.projection h ω).column a b - v ∈ (e.projection h ω).lattice b)

/-- L7.11 splitting part, pp.116–118. The full integer image is the product
of its private-patch images, including the retained size/endpoint rows.
from: U7.11a, F07.integral_product_splitting. -/
def L7_11_split {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂e.law h, SplitImage (e.projection h ω).M

/-- L7.11 column part, p.118. One simultaneous integer translation of Y
absorbs every remote column for ALL e; local residual columns stay bounded.
The constant c is unchanged in this identity.
from: U7.11a, U7.11b, F07.simultaneous_column_reduction. -/
def L7_11_columns {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∃ bound : ℕ → ℕ, ∀ h, ∀ᵐ ω ∂e.law h,
    ∃ t : Fin (e.r h) → IntVec (e.d h),
    ∃ R : Fin (e.r h) → ((b : Fin (e.patches h)) → IntVec (e.dim h b)),
      (∀ a b, (a ∉ (e.projection h ω).localColumns b → R a b = 0) ∧
        R a b ∈ intBox (e.dim h b) (bound ((e.projection h ω).complexity b))) ∧
      ∀ (δ : IntVec (e.r h)) (Y : IntVec (e.d h)),
        (e.projection h ω).M (Y + ∑ a, δ a • t a) + ∑ a, δ a • R a =
          (e.projection h ω).M Y + (e.projection h ω).C δ

/-- L7.11 fiber part, p.118. At each attained first-coordinate value, the
fiber is a product of NONEMPTY affine lattices with direction the appropriate
kernel intersection. Free first rows make every specified retained value attained.
Repair: these fibers are not the original whole image lattices.
from: U7.11a-first, U7.11a, U7.11b, F07.fixed_coordinate_fibers,
F07.free_retained_coordinates. -/
def L7_11_fibers {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂e.law h, ∀ δ : IntVec (e.r h),
    let p := e.projection h ω
    let c := p.C δ + p.c
    (∀ z : (b : Fin (e.patches h)) → IntVec (e.firstRows h b),
      ∃ x ∈ affineLattice (LinearMap.range p.M) c,
        ∀ b, e.firstProjection h ω b (x b) = z b) ∧
    ∀ x₀ ∈ affineLattice (LinearMap.range p.M) c,
      {x | x ∈ affineLattice (LinearMap.range p.M) c ∧
        ∀ b, e.firstProjection h ω b (x b) = e.firstProjection h ω b (x₀ b)} =
      Set.pi univ (fun b => affineLattice
        (p.lattice b ⊓ LinearMap.ker (e.firstProjection h ω b)) (x₀ b))

/-- L7.11, pp.116–118. Integral product splitting, simultaneous discrepancy
absorption and exact retained-coordinate fibers.
from: L7.11-split, L7.11-columns, L7.11-fibers. -/
def L7_11 {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  L7_11_split e ∧ L7_11_columns e ∧ L7_11_fibers e

/-- U7.12a, pp.118–119. Signed weights on actual slots preserve every unit
convention, balance all chunk discrepancies, and give a bounded constant-class
representative. Local total variation is bounded BEFORE using o(P) endpoints.
The realization need only be sufficiently fine; no spare slot at small P is assumed.
from: D7.7, E7.1, U7.9a, U7.9b. -/
def U7_12a {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∃ bound : ℕ → ℕ, ∀ h, ∀ᵐ ω ∂e.law h, ∀ b,
    ∀ᶠ n in atTop, ∃ w : IntVec (e.slotCount h ω n),
      (∀ i ∈ (e.slots h ω n b).mandatory, w i = 1) ∧
      (e.slots h ω n b).e w = 0 ∧
      (e.slots h ω n b).localVariation w ≤ bound ((e.projection h ω).complexity b) ∧
      (e.projection h ω).M ((e.slots h ω n b).Y w) b + (e.projection h ω).c b ∈
        intBox (e.dim h b) (bound ((e.projection h ω).complexity b))

/-- U7.12b, p.119. Bounded integer generators and bounded ordered residue
representatives in bounded dimension give finitely many effective local types.
This is general algebra; remote zero classes are OMITTED, not recorded in
arbitrarily long zero-column lists. No finite index hypothesis is needed.
from: F07.bounded_dimension_types (geometric application: U7.11a, U7.11b, U7.12a). -/
def U7_12b : Prop :=
  ∀ D K R : ℕ, {T : Σ n, Σ k, LocalType n k |
    T.1 ≤ D ∧ T.2.1 ≤ K ∧ BoundedLocalType R T.2.2}.Finite

/-- L7.12 bounded-data part, pp.118–119. The radius depends only on the
local complexity bound N; histories and source dimensions remain unrestricted.
from: U7.11a, U7.11b, U7.12a, F07.local_type_of_counting. -/
def L7_12_bounded {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∀ N : ℕ, ∃ R : ℕ, ∀ h, ∀ᵐ ω ∂e.law h, ∀ b,
    (e.projection h ω).complexity b ≤ N →
    e.dim h b ≤ N ∧ ∀ k : ℕ, ∀ columns : Fin k → Fin (e.r h),
      Function.Injective columns → range columns = ↑((e.projection h ω).localColumns b) →
      k ≤ N ∧ BoundedLocalType R ((e.projection h ω).typeAt b k columns)

/-- L7.12, pp.118–119. A finite set of effective lattice/column/constant
types is chosen BEFORE every remote history, on one conull set per chart law.
Coordinate order is fixed locally and every remote zero column is discarded.
from: L7.12-bounded, U7.12b. -/
def L7_12 {Ω : Type*} [MeasurableSpace Ω] (e : ProjectionExperiment Ω) : Prop :=
  ∀ N : ℕ, ∃ F : Set (Σ n, Σ k, LocalType n k), F.Finite ∧
    ∀ h, ∀ᵐ ω ∂e.law h, ∀ b, (e.projection h ω).complexity b ≤ N →
      ∀ k : ℕ, ∀ columns : Fin k → Fin (e.r h),
        Function.Injective columns → range columns = ↑((e.projection h ω).localColumns b) →
        ⟨e.dim h b, k, (e.projection h ω).typeAt b k columns⟩ ∈ F

end CriticalFK.S12
