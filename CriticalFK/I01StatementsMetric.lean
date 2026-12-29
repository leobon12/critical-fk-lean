import CriticalFK.I01StatementsSpatial
import CriticalFK.S19StatementsEndpoint
import CriticalFK.S22StatementsJoint

/-! Closed metric statements. No arbitrary quantile sequence, sample reader,
normalization or limiting scalar is supplied by a later section. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.I01

/-- E9.13, pp.171--172. from: U9_6c,U9_6d,QuantileLevelChange.
A is the fixed winding quantile of the ordinary Palm experiment. -/
def E9_13_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    S18.PowerGrowth A ξ.val ∧ Tendsto (S18.scale A) atTop atTop

/-- U9.6e, p.172, area-one conclusion. from: P9_7,L9_8,P7_19,L7_27,
L8_8,E7_2,QuantileLevelChange. Repair of S18's fixed-carrier quantifier:
the common probability space is quantified BEFORE selecting its subsequence;
every coordinate is restricted by that same deterministic subsequence. -/
def U9_6e_actual : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∃ lo hi : ℝ≥0, 0 < lo ∧ lo ≤ hi ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
        IsCommonExtraction x → ∃ (r : ℕ → ℕ) (c : ℝ≥0),
          StrictMono r ∧ lo ≤ c ∧ c ≤ hi ∧
          IsCommonExtraction (x.restrict r) ∧ LocallyRigid (x.restrict r) ξ D c

/-- P9.9, pp.171--172. from: E9_13_actual,U9_6e_actual.
The separate ordinary offset specialization remains an earlier bootstrap task. -/
def P9_9 : Prop := E9_13_actual ∧ U9_6e_actual

/-- U10.10-contradiction, pp.179--180. from: P11_13,P10_6,L10_7,
U10_10_approximation,U10_10_nonconstant,U10_10_circuits,P9_9,P8_5. -/
def U10_10_contradiction : Prop := S19.U10_10_contradiction b

/-- U10.10-diameter, p.180. from: U10_10_contradiction,P8_5,
S19.U10_10_diameter; dense vertices and whole-flag mesh are required. -/
def U10_10_diameter_sphere : Prop := S19.U10_10_diameter_sphere b

/-- U10.10-identification, p.180. from: U10_10_contradiction,
U10_10_diameter_sphere,U10_10_circuits,P9_9,P8_5,CompanionIdentification.
Hypotheses are the EARLY common extraction plus the proved local conclusion. -/
def U10_10_identification : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, 0 < c → LocallyRigid x ξ D c →
        S19.U10_10_identification (jointExtraction x D c) x.law b

/-- P10.10, pp.177--180. from: U10_10_contradiction,
U10_10_diameter_sphere,U10_10_identification. The actual quantile A and
actual field/area/loop/sample readers are substituted in the owner's statement. -/
def P10_10 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, 0 < c → LocallyRigid x ξ D c →
        S19.P10_10 A (jointExtraction x D c) x.law

/-- Joint-law bridge, pp.180,211. from: P8_5,CompanionIdentification,
LoopCarrierInverse,finite flag-mesh transfer, S22.U11_7a. Convergence in
probability of the compact graph must be combined with its SAME companions.
This does not follow from three separate convergence-in-law assertions. -/
def JointLawTransfer : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : SpatialData Ω),
    IsCommonExtraction x → ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric),
      ST2.IsCriticalDG ξ D → ∀ c : ℝ≥0, 0 < c →
        S19.P10_10 A (jointExtraction x D c) x.law →
        S03.WeakLimit (fun j => S22.finiteJointMeasure (ST4.size (x.index j))
          (b (x.index j))⁻¹.toNNReal) (S22.targetJointMeasure D c)

/-- P11.14, p.211. from: CommonExtractionExists,P9_9,P10_10,
JointLawTransfer. Equivalent to S22.P11_14 at any of our quantile adapters;
no irrelevant probability-space parameter remains in the proposition. -/
def P11_14 : Prop :=
  (∀ n, 0 < b n) ∧
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
      ∃ (s : ℕ → ℕ) (c : ℝ≥0), StrictMono s ∧ 0 < c ∧
        S03.WeakLimit (fun j => S22.finiteJointMeasure (ST4.size (n (s j)))
          (b (n (s j)))⁻¹.toNNReal) (S22.targetJointMeasure D c)

end CriticalFK.I01
