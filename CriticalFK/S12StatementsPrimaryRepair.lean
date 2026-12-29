import CriticalFK.S12StatementsPrimary
import CriticalFK.S12DefsTargets

noncomputable section
open MeasureTheory Set
namespace CriticalFK.S12

/-- L7.2 encoding, pp.109–110, repaired. Dense ordinary target lists are
required at actual positive canonical callers, not absent address slots.
from: D7.1, L5.10, P5.11, P6.7. -/
def L7_2_encoding_repaired {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) : Prop :=
  (∀ᵐ ω ∂e.law, DenseOrdinaryTargetsOn (activeCallers e ω)
    (e.ordinary ω) (e.target ω) ∧
      ∀ a ∈ activeCallers e ω, volume (Ioo (0 : ℝ) 1 \ e.ordinary ω a) = 0) ∧
    OrdinaryRecovery e

/-- L7.2 joint-law measurability repair, pp.109–110. Every map in the
restricted joint pushforwards is measurable, including the additional readouts
and the finite cylinder projection. No junk pushforward is treated as a law.
from: D7.1-cylinders, L5.10, P5.11, P5.16, P5.17. -/
def L7_2_joint_repaired {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) : Prop :=
  L7_2_joint e ∧ (∀ n, Measurable (e.finiteRead n)) ∧ Measurable e.limitRead ∧
    (∀ k, MeasurableSet (e.survival k)) ∧
    ∀ k, Measurable (primaryCylinder (e.cylinderAddress k) (e.cylinderHorizon k))

/-- L7.2, pp.109–110, repaired printed target. Uniform mesh, preterminal
joint spatial/volume convergence, and additional ordinary-target recovery.
The dense-list domain, null exceptions and measurable joint-law versions are explicit.
from: L7.2-encoding-repaired, L7.2-mesh-exact, L7.2-joint-repaired, P5.16. -/
def L7_2_repaired {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    (e : PrimaryExperiment Ω X) {Raw : ℕ → Type*} [∀ n, TopologicalSpace (Raw n)]
    (spatial : Ω → S09.ComparisonData Raw X) (embed : Ω → ∀ n, Raw n → X) : Prop :=
  L7_2_encoding_repaired e ∧ L7_2_mesh_exact e ∧ L7_2_joint_repaired e ∧
    ∀ᵐ ω ∂e.law, S09.SpatialComparison (spatial ω) (embed ω)

end CriticalFK.S12
