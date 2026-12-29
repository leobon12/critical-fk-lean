import CriticalFK.S49Statements4
import CriticalFK.P47Cylinder
import CriticalFK.P53Shift
import CriticalFK.F12CylinderArea
import CriticalFK.P02Normalization

/-! Measurability and constant shifts for the two-ended sphere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P602
open S49

theorem measurable_twoEndedAt : Measurable twoEndedAt :=
  (P47.measurable_chargedCylinder 2).comp
    (P02.measurable_shift.comp
      (((P47.measurable_cylinderShape 0).comp measurable_snd).prodMk measurable_fst))

theorem measurable_mass : Measurable (fun h : CField => mass 2 h) := by
  simpa only [S49.mass, S41.area, ite_true, Function.comp_def] using
    (Measure.measurable_coe MeasurableSet.univ).comp
      (P53.measurable_criticalChaos deletedPlane)

theorem measurable_massReal : Measurable (fun h : CField => (mass 2 h).toReal) :=
  measurable_mass.ennreal_toReal

instance heightLaw_sfinite : SFinite heightLaw := by
  unfold heightLaw
  infer_instance

instance twoEnded_sfinite : SFinite twoEnded := by
  unfold twoEnded
  infer_instance

theorem shift_twoEndedAt (p : ℝ × S01.ShapeSample) (c : ℝ) :
    shift (twoEndedAt p) c = twoEndedAt (p.1 + c, p.2) := by
  rw [twoEndedAt, ← F12.charged_shift]
  congr 1
  ext φ
  simp only [MoT.S03F1.shift_eval]
  ring

theorem mass_shift (h : CField) (c : ℝ) :
    mass 2 (shift h c) = ENNReal.ofReal (Real.exp (2 * c)) * mass 2 h := by
  simp only [S49.mass, S41.area, ite_true, P53.criticalChaos_shift,
    Measure.smul_apply, smul_eq_mul]

theorem mass_twoEndedAt (p : ℝ × S01.ShapeSample) :
    mass 2 (twoEndedAt p) = ENNReal.ofReal (Real.exp (2 * p.1)) *
      mass 2 (S01.chargedCylinder 2 (S01.cylinderShape 0 p.2)) := by
  rw [twoEndedAt, F12.charged_shift, mass_shift]

theorem twoEnded_shift (c : ℝ) :
    twoEnded.map (fun h => shift h c) = twoEnded := by
  have ht : heightLaw.map (fun p : ℝ × S01.ShapeSample => (p.1 + c, p.2)) =
      heightLaw := by
    unfold heightLaw
    change (((2 : ℝ≥0∞) • volume).prod S01.shapeLaw).map
      (Prod.map (fun m : ℝ => m + c) id) = _
    calc
      _ = (((2 : ℝ≥0∞) • (volume : Measure ℝ)).map (fun m : ℝ => m + c)).prod
          (S01.shapeLaw.map id) :=
        (Measure.map_prod_map _ _
          (show Measurable (fun m : ℝ => m + c) from measurable_id.add_const c)
          measurable_id).symm
      _ = _ := by rw [map_add_right_eq_self, Measure.map_id]
  have hm : Measurable (fun h : CField => shift h c) :=
    P02.measurable_shift.comp (measurable_id.prodMk measurable_const)
  rw [twoEnded, Measure.map_map hm measurable_twoEndedAt]
  simp only [Function.comp_def, shift_twoEndedAt]
  have he := Measure.map_map measurable_twoEndedAt
    ((measurable_fst.add_const c).prodMk measurable_snd) (μ := heightLaw)
  rw [ht] at he
  exact he.symm

end CriticalFK.P602
