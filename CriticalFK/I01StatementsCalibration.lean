import CriticalFK.I01StatementsMetric
import CriticalFK.I01StatementsTop
import CriticalFK.S03StatementsCombinatorics

/-! Closed calibration and the missing joint continuous-rescaling bridge. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
namespace CriticalFK.I01

/-- U3.units, p.27. from: the explicit square-root/log formula. -/
def PerimeterUnits : Prop := S03.U3_units
/-- U11.7b, p.212. from: T1_1,FiniteSetup,P11_14,FiniteLawIdentification. -/
def U11_7b : Prop := S22.U11_7b
/-- E11.22, p.212. from: P11_14,U11_7b,U11_7a. -/
def E11_22 : Prop := S22.E11_22
/-- U11.7c, p.212. from: E11_22,P11_14,U11_7b. -/
def U11_7c : Prop := S22.U11_7c
/-- General inverse response, p.212. from: bounded convergence, IVT. -/
def CalibrationInverse : Prop := S22.CalibrationInverse
/-- U11.7g, p.212. from: E11_22,E11_23,U11_7b. -/
def U11_7g : Prop := S22.U11_7g
/-- General subsequence lemma, p.212. from: elementary topology. -/
def CommonSubsequenceLimit : Prop := S22.CommonSubsequenceLimit
/-- General compact graph rescaling, p.212. from: U11_7a. -/
def GraphRescaling : Prop := S22.GraphRescaling

/-- Joint continuous-mapping repair, p.212. from: GraphRescaling,
FiniteLawIdentification,TargetLawIdentification,U11_7b and weak continuous
mapping. All companion coordinates and the mesh remain in the joint law.
S22.GraphRescaling alone only handles deterministic graphs. -/
def JointRescalingTransfer : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ (u v : ℕ → ℝ) (n : ℕ → ℕ) (c : ℝ≥0),
    (∀ k, 0 < u k) → (∀ k, 0 < v k) → 0 < c →
    S03.WeakLimit (fun k => S22.finiteJointMeasure (ST4.size (n k))
      (u k)⁻¹.toNNReal) (S22.targetJointMeasure D c) →
    Tendsto (fun k => v k * u k) atTop (𝓝 (c : ℝ)⁻¹) →
    S03.WeakLimit (fun k => S22.finiteJointMeasure (ST4.size (n k))
      (v k).toNNReal) (S22.targetJointMeasure D 1)

end CriticalFK.I01
