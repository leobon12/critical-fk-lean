import CriticalFK.P52CylinderArea
import CriticalFK.P52RandomField
import CriticalFK.P47Cylinder
import CriticalFK.P53Covariance
import MoT.S03S2H

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01 MoT.Anc

theorem charged_critical_locGFF : LocGFF deletedPlane
    (shapeLaw.map (fun ω => chargedCylinder 2 (criticalCylinderField ω))) := by
  have hs : LocGFF deletedPlane
      (shapeLaw.map (fun ω => chargedCylinder 2 (cylinderShape 0 ω))) := by
    simp only [charged_shape]
    exact MoT.S03S2.locGFF_add
      ((P47.measurable_chargedCylinder 2).comp P47.measurable_lateralField).aemeasurable
      (fun z => ((P47.measurable_radial_plane 0).comp
        (measurable_id.prodMk measurable_const)).neg)
      ((ae_radial_continuous 0).mono fun ω hc =>
        (hc.comp_continuousOn continuousOn_lognorm).neg)
      (P47.charged_lateral_locGFF 2)
  simp only [criticalCylinderField]
  simp_rw [charged_shift]
  unfold shift
  simpa only [Function.comp_def, Pi.neg_apply] using MoT.S03S2.locGFF_add'
    ((P47.measurable_chargedCylinder 2).comp (P47.measurable_cylinderShape 0)).aemeasurable
    (fun _ => (P47.measurable_criticalTotal P47.measurable_lateralCritical).ennreal_toReal.log.neg.div_const 2)
    (fun _ => continuousOn_const) hs

theorem conf_exp_deleted {V : Window} (hi : InjOn Complex.exp (points V)) :
    MoT.Conf Complex.exp V deletedPlane :=
  ⟨Complex.differentiable_exp.differentiableOn, hi,
    fun z _ => MoT.S08K.mem_del.2 (Complex.exp_ne_zero z)⟩

theorem charged_exp_chart {V : Window} (hi : InjOn Complex.exp (points V))
    (h : CylinderField) :
    MoT.chg 2 V Complex.exp (chargedCylinder 2 h) = cylinderChart V h := by
  have hf := conf_exp_deleted hi
  have hu : ContinuousOn (fun z : ℂ => -(2 * Real.log ‖z‖)) (points deletedPlane) :=
    (continuousOn_const.mul continuousOn_lognorm).neg
  rw [P47.chargedCylinder_eq_add, MoT.S03S2.chg_eq 2 hf,
    MoT.S03S2.comp_add hf h hu]
  have he : (fun z : ℂ => -(2 * Real.log ‖Complex.exp z‖)) =
      fun z => -(MoT.corr 2 Complex.exp z) := by
    funext z
    norm_num [MoT.corr, MoT.Q, QuantumZipper.Qc, Complex.deriv_exp]
  rw [he, MoT.S03S2.reg_neg (MoT.S03S2.loc_cont (hf.corr_cont 2))]
  simp only [add_assoc, neg_add_cancel, add_zero]
  rfl

theorem measurable_cylinderChart {V : Window} (hi : InjOn Complex.exp (points V)) :
    Measurable (fun ω => cylinderChart V (criticalCylinderField ω)) :=
  (MoT.S03F1.measurable_comp (conf_exp_deleted hi)).comp
    (P47.measurable_criticalCylinderField P47.measurable_lateralCritical)

theorem cylinderChart_locGFF {V : Window} (hi : InjOn Complex.exp (points V)) :
    LocGFF V (shapeLaw.map (fun ω => cylinderChart V (criticalCylinderField ω))) := by
  have ht := MoT.S03S2.locGFF_chg 2 (conf_exp_deleted hi) charged_critical_locGFF
  have hm : Measurable (fun ω => chargedCylinder 2 (criticalCylinderField ω)) :=
    (P47.measurable_chargedCylinder 2).comp
      (P47.measurable_criticalCylinderField P47.measurable_lateralCritical)
  rw [Measure.map_map (MoT.measurable_chg 2 (conf_exp_deleted hi)) hm] at ht
  simpa only [Function.comp_def, charged_exp_chart hi] using ht

#print axioms charged_critical_locGFF
#print axioms cylinderChart_locGFF
end CriticalFK.P52
