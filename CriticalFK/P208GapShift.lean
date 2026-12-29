import CriticalFK.P208RelativeLift

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter LQGMetric
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- Constant shifts are jointly measurable in the real field and the
shift, including on an empty window. -/
theorem measurable_field_shift {X : Type*} [MeasurableSpace X] {U : Window}
    {f : X → Fld U} {c : X → ℝ} (hf : Measurable f) (hc : Measurable c) :
    Measurable (fun x => shift (f x) (c x)) := by
  apply measurable_distOn_iff.mpr
  intro φ
  simp only [Lib.N25_2Pin.shift_apply]
  exact ((measurable_distOn_apply φ).comp hf).add (hc.mul_const _)

/-- The retained gap reconstructs the entire original real field from
its normalization at the counted wall. -/
theorem realWallGap_reconstruct {T : PlaneField} {W : Wall}
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W)) :
    T = shift (liftAtWall (reduceField commonPeriod T) W) (realWallGap T W) := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.mp hT.1
  have hg : realWallGap T W = (j : ℝ) * commonPeriod := by
    unfold realWallGap
    conv_lhs => lhs; rw [hj]
    rw [Lib.N21_2.shift_apply, Classical.choose_spec P205.exists_unit]
    ring
  rw [hg]
  exact hj

theorem realWallGap_period {T : PlaneField} {W : Wall}
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W)) :
    ∃ j : ℤ, realWallGap T W = (j : ℝ) * commonPeriod := by
  obtain ⟨j, hj⟩ := Lib.N21_2.reduce_eq_iff.mp hT.1
  refine ⟨j, ?_⟩
  unfold realWallGap
  conv_lhs => lhs; rw [hj]
  rw [Lib.N21_2.shift_apply, Classical.choose_spec P205.exists_unit]
  ring

/-- Passing to the other Palm normalization reverses the retained gap.
The premise identifies the first field with its actual chosen lift. -/
theorem realWallGap_reverse {J : AuxiliaryField} {W V : Wall}
    (hW : LiftAtWall J W (liftAtWall J W))
    (hV : LiftAtWall J V (liftAtWall J V)) :
    realWallGap (liftAtWall J V) W = -realWallGap (liftAtWall J W) V := by
  unfold realWallGap
  rw [hV.1, hW.1]
  ring

/-- The mark records the actual level, so it supplies the actual side
mean used after conditioning on the two walls. -/
theorem actualLevel_realWallGap {T : PlaneField} {W : Wall} (hW : W.Valid)
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W)) :
    IsActualLevel T W (actualLevel T W) ∧
      actualLevel T W = integerHeight W.level + realWallGap T W := by
  exact P205.actualLevel_eq hW rfl hT (Classical.choose_spec P205.exists_unit)

theorem sideHeight_realWallGap {T : PlaneField} {W : Wall} (hW : W.Valid)
    (hT : LiftAtWall (reduceField commonPeriod T) W
      (liftAtWall (reduceField commonPeriod T) W)) (s : Side) :
    sideHeight (actualLevel T W) s = W.datum s + realWallGap T W := by
  rw [(actualLevel_realWallGap hW hT).2]
  simp only [Wall.datum, sideHeight]
  ring

end CriticalFK.P208
