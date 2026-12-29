import CriticalFK.P602Plan
import MoT.AncBTest2

/-! Normalization and the end chart, at every height on the good shape event. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P710
open S01 S49

theorem normalizedArea_probability {ω : ShapeSample}
    (hp : positiveFinite (criticalTotal ω)) :
    IsProbabilityMeasure (normalizedCylinderArea ω) := by
  constructor
  change (criticalTotal ω)⁻¹ * criticalTotal ω = 1
  exact ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne

theorem cylinderState_area {ω : ShapeSample}
    (hp : positiveFinite (criticalTotal ω)) :
    ((criticalCylinderState ω).2 : Measure ST2.Sphere) =
      (normalizedCylinderArea ω).map pt := by
  apply P49.probabilityVersion_exact
  exact (Measure.isProbabilityMeasure_map_iff P49.measurable_pt.aemeasurable).2
    (normalizedArea_probability hp)

theorem area_twoEndedAt {ω : ShapeSample}
    (ha : S41.area 2 (chargedCylinder 2 (cylinderShape 0 ω)) =
      criticalCylinderMeasure ω) (m : ℝ) :
    S41.area 2 (twoEndedAt (m, ω)) =
      ENNReal.ofReal (Real.exp (2 * m)) • criticalCylinderMeasure ω := by
  rw [twoEndedAt, F12.charged_shift]
  simpa only [S41.area, ite_true, P53.criticalChaos_shift] using
    congrArg (fun μ : Measure ℂ => ENNReal.ofReal (Real.exp (2 * m)) • μ) ha

theorem stateOf_twoEndedAt {ω : ShapeSample} {a : ℂ} (ha : a ≠ 0)
    (hp : positiveFinite (criticalTotal ω))
    (harea : S41.area 2 (chargedCylinder 2 (cylinderShape 0 ω)) =
      criticalCylinderMeasure ω)
    (hr : RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1)
    (m : ℝ) : StateOf (twoEndedAt (m, ω)) a (endMarkedState (ω, pt a)) := by
  have hm : S49.mass 2 (twoEndedAt (m, ω)) =
      ENNReal.ofReal (Real.exp (2 * m)) * criticalTotal ω := by
    change S41.area 2 (twoEndedAt (m, ω)) univ = _
    rw [area_twoEndedAt harea, Measure.smul_apply, smul_eq_mul]
    rfl
  have hepos : 0 < ENNReal.ofReal (Real.exp (2 * m)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hl : Real.log (S49.mass 2 (twoEndedAt (m, ω))).toReal =
      2 * m + Real.log (criticalTotal ω).toReal := by
    rw [hm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Real.log_mul (Real.exp_ne_zero _) (ENNReal.toReal_pos hp.1.ne' hp.2.ne).ne',
      Real.log_exp]
  refine ⟨ha, ?_, ?_, ?_, ?_⟩
  · rw [hm]
    exact ENNReal.mul_pos hepos.ne' hp.1.ne'
  · rw [hm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.2
  · rw [P54.endMarked_localField ha hr, criticalCylinderField,
      F12.charged_shift, MoT.Anc8.chg_shift (P54.conf_mul_deleted ha),
      hl, twoEndedAt, F12.charged_shift]
    change shift (chg 2 deletedPlane (fun z => a * z)
      (chargedCylinder 2 (cylinderShape 0 ω))) _ =
      shift (chg 2 deletedPlane (fun z => a * z)
        (shift (chargedCylinder 2 (cylinderShape 0 ω)) m)) _
    rw [MoT.Anc8.chg_shift (P54.conf_mul_deleted ha)]
    ext φ
    simp only [MoT.S03F1.shift_eval]
    ring
  · rw [endMarkedState, P49.resampledState_area, cylinderState_area hp,
      Measure.map_map (ST2.normalizingMap ![pt 0, pt a, pole]).symm.continuous.measurable
        P49.measurable_pt]
    have he : (ST2.normalizingMap ![pt 0, pt a, pole]).symm ∘ pt =
        (fun z => pt (z / a)) := by
      funext z
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_comm] using
        P54.normalizing_end_inverse_pt ha z
    have hmap : Measurable (fun z : ℂ => pt (z / a)) :=
      P49.measurable_pt.comp (measurable_id.div_const a)
    rw [he, normalizedCylinderArea, Measure.map_smul _ hmap.aemeasurable,
      area_twoEndedAt harea, Measure.map_smul _ hmap.aemeasurable, smul_smul, hm,
      ENNReal.mul_inv (Or.inl hepos.ne') (Or.inl ENNReal.ofReal_ne_top), mul_assoc,
      mul_comm (criticalTotal ω)⁻¹ (ENNReal.ofReal (Real.exp (2 * m))),
      ← mul_assoc, ENNReal.inv_mul_cancel hepos.ne' ENNReal.ofReal_ne_top, one_mul]

end CriticalFK.P710
