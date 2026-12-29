import CriticalFK.I01StatementsTop
import CriticalFK.P418Target
import CriticalFK.P60Graphs

/-! P501: `I01.TargetLawIdentification`, pp.4,211. The two selected sphere laws are the same law
(P266, uniqueness of the limit), so the two metric selectors are one choice from one predicate; the
CLE4 laws are the same choice; the two full graphs are the same compact set. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace CriticalFK.P501

theorem criticalMetric_eq (D : ST2.DGMetric) : ST2.criticalMetric D = ST4.criticalMetric D := by
  unfold ST2.criticalMetric ST4.criticalMetric
  rw [P266.pcrit_eq]

theorem cle_eq : ST3.cle4Law = ST4.cleLaw := rfl

theorem target_graph_eq (D : ST2.DGMetric) (h : ST2.HMinusOne) :
    ST3.metricGraph (S22.targetMetric D 1 h) = ST4.fullGraph (ST4.criticalMetric D h) := by
  apply SetLike.coe_injective
  rw [ST3.metricGraph_coe, ST4.fullGraph_spec_of P60.FullGraphExists_of, ← criticalMetric_eq]
  ext p
  have e : S22.targetMetric D 1 h (p.first, p.second) =
      (ST2.criticalMetric D h (p.first, p.second)).toNNReal := by
    simp [S22.targetMetric]
  change p.height = _ ↔ p.height = _
  rw [e]

theorem targetObservation_eq (D : ST2.DGMetric) :
    S22.targetObservation D 1 = ST4.targetValue (ST4.criticalMetric D) := by
  funext x
  unfold S22.targetObservation ST4.targetValue
  rw [target_graph_eq]

/-- The text of `I01.TargetLawIdentification` without its premise T1.1. -/
theorem targetLaw_identification (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) :
    S22.targetJointMeasure D 1 =
      (ST4.targetLaw (ST4.criticalMetric D) : Measure ST3.JointWithMesh) := by
  have hm : ST4.TargetMeasurable (ST4.criticalMetric D) := by
    unfold ST4.TargetMeasurable
    rw [← targetObservation_eq]
    exact P418.targetObservation_measurable hD 1
  rw [ST4.targetLaw_exact_of _ hm, ← targetObservation_eq]
  unfold S22.targetJointMeasure
  rw [P266.pcrit_eq, cle_eq]
  rfl

theorem TargetLawIdentification_of : CriticalFK.I01.TargetLawIdentification :=
  fun _ => targetLaw_identification

end CriticalFK.P501
