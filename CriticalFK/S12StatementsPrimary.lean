import CriticalFK.S12DefsCoding
import CriticalFK.S12DefsVariational
import CriticalFK.S12DefsCylinders

/-! Proposition-valued specifications. `e` is the owner's actual coupled
all-target experiment, NOT a universally quantified arbitrary law. Its data-only
interface makes the required adapter explicit. No listed proposition is a
hypothesis of another proposition. Proofs may use their `from:` dependencies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12
universe u v

/-- D7.1 coding obligation, p.109. The product of J1 path, real, discrete
and cemetery coordinates is a standard Borel carrier.
from: the existing J1 Borel construction. -/
def D7_1_borel : Prop := StandardBorelSpace PrimaryInput

/-- D7.1 path-cylinder obligation, pp.109–110. Stopped J1 path coding has
the specified evaluations and is measurable; terminal lifetimes are not tested.
from: the existing cadlag path carrier and deterministic stopping. -/
def D7_1_cylinders : Prop :=
  Measurable (fun p : SidePath × ℝ≥0 => cylinderPath p.1 p.2) ∧
    ∀ w h u, cylinderPath w h u = w (h * min u 1)

/-- D7.1 extension obligation, pp.109–110. Compatible finite-route marginals
extend to the actual countable primary law, uniquely. The zero fallback is
removed by this proposition, not by a structure field.
from: P5.11, P6.7, countable measure extension. -/
def D7_1_projective (enumerate : ℕ ≃ Address)
    (finite : (n : ℕ) → Measure (Fin n → Unit ⊕ PrimaryNode)) : Prop :=
  IsPrimaryExtension enumerate finite (projectivePrimaryLaw enumerate finite) ∧
    ∀ μ, IsPrimaryExtension enumerate finite μ → μ = projectivePrimaryLaw enumerate finite

/-- D7.1, p.109. Fresh sources are assigned once at canonical births; compatible
orders give the same unranked primary law. Zero-perimeter births have no source.
from: E5.1, P5.3, P5.11, P6.7. -/
def D7_1 {Ω X : Type*} [MeasurableSpace Ω] (e : PrimaryExperiment Ω X) : Prop :=
  IsProbabilityMeasure e.law ∧ Measurable e.tree ∧
  (∀ᵐ ω ∂e.law, (∃ root, e.tree ω [] = .inr root) ∧ 0 < e.perimeter ω [] ∧
    ∀ a node, e.tree ω a = .inr node → node.1 = e.birth ω a ∧
      node.2.2.2.2.2.1 = e.area ω a) ∧
  (∀ priority, priority.Nodup → Measurable (e.scheduledTree priority) ∧
    e.law.map (e.scheduledTree priority) = e.law.map e.tree) ∧
  (∀ᵐ ω ∂e.law, PrefixClosed (e.tree ω) ∧
    ∀ a, e.source ω a = if FreshBirth e ω a then
      sourceFraction (e.pool ω) (e.birth ω a) (e.perimeter ω a) else none) ∧
  (∀ a A, MeasurableSet[e.birthPast a] A →
    (∀ ω ∈ A, FreshBirth e ω a ∧ 0 < e.perimeter ω a) →
    ∀ B : Set ℝ, MeasurableSet B →
      e.law (A ∩ {ω | ∃ u ∈ B, e.source ω a = some u}) =
        e.law A * volume (B ∩ Ioo 0 1))

/-- L7.2 encoding part, pp.109–110. Dense ordinary lists recover every
additional ordinary preterminal prefix with a single Borel reader.
from: D7.1, L5.10, P5.11, P6.7. -/
def L7_2_encoding {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) : Prop :=
  (∀ᵐ ω ∂e.law, DenseOrdinaryTargets (e.ordinary ω) (e.target ω)) ∧ OrdinaryRecovery e

/-- L7.2 mesh part, pp.109–110. A finite truncation controls all remaining
cells; this is stronger than shrinking each individual branch.
from: P5.3, P6.7, L6.8. -/
def L7_2_mesh {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (e : PrimaryExperiment Ω X) : Prop :=
  ∀ᵐ ω ∂e.law, UniformCellMesh (e.cell ω) (e.remaining ω)

/-- L7.2 mesh repair, pp.109–110. Pairwise uniform mesh also has the intended
meaning on general metric carriers; use this version in the printed assembly.
from: P5.3, P6.7, L6.8. -/
def L7_2_mesh_exact {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (e : PrimaryExperiment Ω X) : Prop :=
  ∀ᵐ ω ∂e.law, UniformCellMeshExact (e.cell ω) (e.remaining ω)

/-- L7.2 joint part, pp.109–110. Finite compact-survival readouts, countable
codes and domain volumes converge jointly. The unit at P=B_n is 1/(2n).
from: L5.10, P5.11, P5.16, P5.17, P6.7, L6.8. -/
def L7_2_joint {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) : Prop :=
  (∀ n, Measurable (e.finiteTree n)) ∧ Measurable e.tree ∧
  (∀ n, Measurable (fun ω a => scaledTriangleArea e n ω a)) ∧
  Measurable e.area ∧ JointCodeConvergenceExact e

/-- L7.2, pp.109–110. Countable primary input with uniform mesh, joint
volume convergence and spatial upper comparisons in one coupling.
Repair: P5.17 is explicitly needed for volumes, in addition to P5.16.
from: L7.2-encoding, L7.2-mesh, L7.2-joint, P5.16. -/
def L7_2 {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    (e : PrimaryExperiment Ω X) {Raw : ℕ → Type*} [∀ n, TopologicalSpace (Raw n)]
    (spatial : Ω → S09.ComparisonData Raw X) (embed : Ω → ∀ n, Raw n → X) : Prop :=
  L7_2_encoding e ∧ L7_2_mesh_exact e ∧ L7_2_joint e ∧
    ∀ᵐ ω ∂e.law, S09.SpatialComparison (spatial ω) (embed ω)

/-- U7.2a, p.110. Resampling the continuum realization conditionally on the
tree preserves both specified marginals and gives the conditional-product law.
It makes no claim about a previous realization/readout coupling.
from: L7.2, X-Disintegration. -/
def U7_2a : Prop :=
  ∀ (T R E : Type*) [MeasurableSpace T] [MeasurableSpace R] [MeasurableSpace E],
    ∀ (μ : Measure (T × R)) (ν : Measure (T × E)) (κ : Kernel T E),
      IsProbabilityMeasure μ → IsProbabilityMeasure ν → IsMarkovKernel κ →
      (μ.map Prod.fst) ⊗ₘ κ = ν →
      let ρ := conditionalRealization μ κ
      IsProbabilityMeasure ρ ∧ ρ.map Prod.fst = μ ∧
        ρ.map (fun x => (x.1.1, x.2)) = ν ∧ ConditionalProductIdentity μ κ ρ

/-- D7.3, p.110. Countably many exact incidence-based port/subpath tests in
deterministic units give measurable compactified numerical readouts.
`value` is the actual variational functional, including the polyhedral EL
functional supplied by S15; proving its measurability is part of this node.
from: L7.2, P5.16. -/
def D7_3 {Ω : Type*} [MeasurableSpace Ω] (value : Ω → ℕ → ℝ≥0∞) : Prop :=
  Measurable value ∧ ∀ q c ε,
    MeasurableSet {ω | budgetReadout (value ω q) c ε}

/-- U7.3a, p.110. Neutral finite refinements cover every flag lift, shrink in
upper-image mesh and cover complete protected stars eventually.
from: D7.3, L7.2, P5.16. -/
def U7_3a {Ω X : Type*} [MeasurableSpace Ω] [PseudoMetricSpace X]
    (μ : Measure Ω) (size : ℕ → ℕ+)
    (cover : Ω → (n k : ℕ) → PieceCover (size n) X)
    (image : Ω → (n : ℕ) → ST1.Flag (size n) → ST1.Triangle → Set X)
    (star : (n : ℕ) → ST1.Flag (size n) → Set (ST1.Flag (size n)))
    (flags : Ω → (n : ℕ) → Set (ST1.Flag (size n))) (buffer : Set X) : Prop :=
  ∀ᵐ ω ∂μ,
    (∀ n k, (cover ω n k).AllLifts (image ω n)) ∧
    (∀ ε > 0, ∃ k, ∀ᶠ n in atTop, (cover ω n k).MeshBelow ε) ∧
    ∃ k, ∀ᶠ n in atTop,
      (cover ω n k).StarComplete (star n) (flags ω n) buffer

/-- L7.4, p.111. Mutual compact/open sandwiches on the SAME raw witnesses
and cost units give the same two regularized passage profiles. The geometric
all-lift/positive-margin argument supplies precisely `CofinalArrays`.
Repair: unrelated raw maps or unrelated cost units are not compared.
from: D7.3, U7.3a, P5.16. -/
def L7_4_passage : Prop :=
  ∀ (W : ℕ → Type*) (a b : ObservationArray W), CofinalArrays a b → SameProfiles a b

/-- L7.4 variational part, p.111. The same raw Euclidean flag areas and
mutually cofinal curve families give identical regularized extremal lengths.
from: U7.3a, P5.16, antitonicity of S15.extremalLength under family inclusion. -/
def L7_4_variational : Prop :=
  ∀ (X : ℕ → Type*) [∀ n, MetricSpace (X n)] [∀ n, MeasurableSpace (X n)]
    [∀ n, BorelSpace (X n)] (a b : VariationalArray X), CofinalVariational a b →
      a.lowerProfile = b.lowerProfile ∧ a.upperProfile = b.upperProfile

/-- L7.4, p.111. Both passage and polyhedral variational profiles agree after
regularization on the same raw maps. The actual S15 EL functional is reused.
from: L7.4-passage, L7.4-variational. -/
def L7_4 : Prop := L7_4_passage.{u} ∧ L7_4_variational.{v}

/-- L7.4 lower-envelope step, p.111; same raw witnesses and costs.
from: U7.3a, positive-margin curve-family inclusions. -/
def L7_4_lower : Prop :=
  ∀ (W : ℕ → Type*) (a b : ObservationArray W), CofinalArrays a b →
    a.lowerProfile = b.lowerProfile

/-- L7.4 upper-envelope step, p.111; no threshold convergence assumed.
from: U7.3a, positive-margin curve-family inclusions. -/
def L7_4_upper : Prop :=
  ∀ (W : ℕ → Type*) (a b : ObservationArray W), CofinalArrays a b →
    a.upperProfile = b.upperProfile

end CriticalFK.S12
