import CriticalFK.I01DefsTop

/-! Closed top-level obligations. None is an axiom or a theorem field.
The law bridges are necessary because ST4 deliberately uses its own total
selectors whereas S22 uses the older ST1/ST2/ST3 selectors. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal
namespace CriticalFK.I01

/-- T1.1, p.4. from: the complete ST4 continuum construction. -/
def T1_1 : Prop := ST4.T1_1
/-- E1.1--E1.2, pp.3--5. from: ST1 finite model and uniformization. -/
def FiniteSetup : Prop := ST4.FiniteSetup
/-- Remark following T1.2, p.5. from: DG normalization and graph rescaling. -/
def MetricNormalization : Prop := ST4.MetricNormalizationRemark

/-- Carrier repair, pp.3--5,211. from: FiniteSetup,
S22.FiniteCarrierCompatibility, uniqueness of normalized uniformization and
interface-loop representatives. This identifies occurrences with multiplicity. -/
def FiniteLawIdentification : Prop := FiniteSetup →
  ∀ (n : ℕ+) (a : ℝ≥0), S22.finiteJointMeasure n a =
    ((ST4.finiteRandom n a).law : Measure ST3.JointWithMesh)

/-- Continuum selector repair, pp.4,211. from: T1_1, uniqueness of Pcrit and
CLE4, uniqueness of the completed metric for the SAME field. -/
def TargetLawIdentification : Prop := T1_1 →
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    S22.targetJointMeasure D 1 =
      (ST4.targetLaw (ST4.criticalMetric D) : Measure ST3.JointWithMesh)

/-- Mesh projection, (1.7), p.5. from: P13.mesh_law_iff and the zero fourth
coordinate of ST4.targetValue. This is a general topology statement, not an FK
tightness or convergence assumption. -/
def MeshProjection : Prop :=
  ∀ M : ST2.HMinusOne → ST2.SphereDistance, ST4.TargetMeasurable M →
    ∀ μ : ℕ → ProbabilityMeasure ST3.JointWithMesh,
      Tendsto μ atTop (𝓝 (ST4.targetLaw M)) →
      ∀ ε : ℝ, 0 < ε → Tendsto
        (fun k => (μ k : Measure ST3.JointWithMesh) {x | ε < (x.2 : ℝ)})
        atTop (𝓝 0)

/-- E11.23, p.212. from: U11_7b,U11_7c. -/
def E11_23 : Prop := S22.E11_23
/-- U11.7d, p.212. from: P9_9,E9_13,U11_7g,P11_14. -/
def U11_7d : Prop := S22.U11_7d
/-- U11.7e, p.212. from: P11_14,U11_7g,U11_7d. -/
def U11_7e : Prop := S22.U11_7e
/-- L11.15, pp.211--212. from: E11_23,U11_7d,U11_7e. -/
def L11_15 : Prop := S22.L11_15
/-- T1.2 joint clause, p.5. from: L11_15,FiniteLawIdentification,
TargetLawIdentification,MeshProjection,T1_1,FiniteSetup. -/
def JointUniversality : Prop := ST4.JointUniversality
/-- T1.2, p.5. from: T1_1,FiniteSetup,JointUniversality,MetricNormalization. -/
def T1_2 : Prop := ST4.T1_2

end CriticalFK.I01
