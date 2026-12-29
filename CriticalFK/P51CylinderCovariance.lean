import CriticalFK.P51Probability
import CriticalFK.P53Covariance
import CriticalFK.P47Cylinder
import CriticalFK.P52CylinderArea

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P51
open S01 MoT.S03S2

theorem critical_covariance_locGFF (hE : S01.E2_1) {U V : Window}
    {P : Measure (Fld U)} (H : MoT.Anc.LocGFF U P) {f : ℂ → ℂ}
    (hf : MoT.ConfOnto f V U) :
    ∀ᵐ h ∂P, (criticalChaos (MoT.chg 2 V f h)).map f = criticalChaos h := by
  have hm := MoT.measurable_chg 2 hf.conf
  have H' := locGFF_chg 2 hf.conf H
  filter_upwards [P47.criticalGood_locGFF hE H,
    ae_of_ae_map hm.aemeasurable (P47.criticalGood_locGFF hE H')] with h hh hh'
  exact P53.criticalChaos_conf_of_limits hf hh.1 hh'.1 hh.2.2 hh'.2.2

theorem translate_inverse (s : ℝ) (z : ℂ) :
    (Real.exp s : ℂ) * ((Real.exp (-s) : ℂ) * z) = z := by
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]

theorem confOnto_translate (s : ℝ) :
    MoT.ConfOnto (fun z : ℂ => (Real.exp (-s) : ℂ) * z) deletedPlane deletedPlane := by
  refine ⟨(P50.conf_translate s).diff, (P50.conf_translate s).maps,
    (P50.conf_translate s).inj, ?_⟩
  intro z hz
  refine ⟨(Real.exp s : ℂ) * z, ?_, ?_⟩
  · simpa using (P50.conf_translate (-s)).maps hz
  · simpa using translate_inverse (-s) z

theorem charged_translate (γ s : ℝ) (h : CylinderField) :
    MoT.chg γ deletedPlane (fun z : ℂ => (Real.exp (-s) : ℂ) * z)
      (chargedCylinder (ST2.QGamma γ) h) =
        chargedCylinder (ST2.QGamma γ) (translateCylinder s h) := by
  have hf := P50.conf_translate s
  have hc := P52.continuousOn_lognorm.const_mul (ST2.QGamma γ)
  rw [P47.chargedCylinder_eq_add, chg_eq γ hf, comp_add hf h (u := fun z => -(ST2.QGamma γ * Real.log ‖z‖)) hc.neg]
  rw [P47.chargedCylinder_eq_add, add_assoc]
  have hcomp : ContinuousOn (fun z : ℂ => -(ST2.QGamma γ *
      Real.log ‖(Real.exp (-s) : ℂ) * z‖)) (points deletedPlane) :=
    hc.neg.comp hf.diff.continuousOn hf.maps
  rw [← reg_add (loc_cont hcomp) (loc_cont (hf.corr_cont γ))]
  congr 1
  apply reg_congr
  intro z hz
  have hd : deriv (fun w : ℂ => (Real.exp (-s) : ℂ) * w) z = (Real.exp (-s) : ℂ) := by
    simpa using ((hasDerivAt_id z).const_mul (Real.exp (-s) : ℂ)).deriv
  simp only [MoT.corr, hd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _)
      (norm_ne_zero_iff.mpr ((P50.mem_deleted z).1 hz)), Real.log_exp]
  change -(ST2.QGamma γ * (-s + Real.log ‖z‖)) +
    ST2.QGamma γ * -s = -(ST2.QGamma γ * Real.log ‖z‖)
  ring

theorem map_translate_inverse (s : ℝ) (μ ν : Measure ℂ)
    (h : μ.map (fun z : ℂ => (Real.exp (-s) : ℂ) * z) = ν) :
    μ = translateArea s ν := by
  rw [translateArea, ← h, Measure.map_map (show Measurable (fun z : ℂ => (Real.exp s : ℂ) * z) from measurable_const.mul measurable_id)
    (show Measurable (fun z : ℂ => (Real.exp (-s) : ℂ) * z) from measurable_const.mul measurable_id)]
  simpa only [Function.comp_def, translate_inverse] using (show μ = μ.map (fun x => x) from Measure.map_id.symm)

theorem cylinderShape_locGFF (a : ℝ) :
    MoT.Anc.LocGFF deletedPlane (shapeLaw.map (cylinderShape a)) := by
  have he (ω : ShapeSample) : cylinderShape a ω = lateralField ω +
      regular deletedPlane (fun z => -radialDeficit a ω (Real.log ‖z‖)) := by
    rw [reg_neg (P47.radial_plane_locallyIntegrable a ω)]
    rfl
  change MoT.Anc.LocGFF deletedPlane (shapeLaw.map (fun ω => cylinderShape a ω))
  simp_rw [he]
  exact locGFF_add P47.measurable_lateralField.aemeasurable
    (fun z => ((P47.measurable_radial_plane a).comp (measurable_id.prodMk measurable_const)).neg)
    ((P52.ae_radial_continuous a).mono fun ω hω =>
      (hω.comp_continuousOn P52.continuousOn_lognorm).neg) P47.lateralField_locGFF

theorem shift_locGFF {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
    {U : Window} {h : Ω → Fld U} (hm : Measurable h) {c : Ω → ℝ} (hc : Measurable c)
    (H : MoT.Anc.LocGFF U (P.map h)) :
    MoT.Anc.LocGFF U (P.map (fun ω => shift (h ω) (c ω))) :=
  locGFF_add' hm.aemeasurable (fun _ => hc) (fun _ => continuousOn_const) H

theorem charge_locGFF {P : Measure CylinderField} [SFinite P]
    (q : ℝ) (H : MoT.Anc.LocGFF deletedPlane P) :
    MoT.Anc.LocGFF deletedPlane (P.map (chargedCylinder q)) := by
  change MoT.Anc.LocGFF deletedPlane (P.map (fun h => chargedCylinder q h))
  simp_rw [P47.chargedCylinder_eq_add]
  exact locGFF_add' aemeasurable_id (fun _ => measurable_const)
    (fun _ => (continuousOn_const.mul P52.continuousOn_lognorm).neg)
    (by simpa using H)

theorem criticalCylinder_locGFF :
    MoT.Anc.LocGFF deletedPlane (shapeLaw.map criticalCylinderField) := by
  apply shift_locGFF (P47.measurable_cylinderShape 0)
  · exact ((P47.measurable_criticalTotal measurable_lateralCritical).ennreal_toReal.log.neg).div_const 2
  · exact cylinderShape_locGFF 0

theorem critical_translate_area (hE : S01.E2_1)
    (hD : S01.U2_5_DerivativeCylinder) (s : ℝ) :
    ∀ᵐ ω ∂shapeLaw,
      criticalChaos (chargedCylinder 2 (translateCylinder s (criticalCylinderField ω))) =
        translateArea s (normalizedCylinderArea ω) := by
  have hm := (P47.measurable_chargedCylinder 2).comp
    (P47.measurable_criticalCylinderField measurable_lateralCritical)
  haveI : IsProbabilityMeasure (shapeLaw.map criticalCylinderField) := by
    have := P47.measurable_criticalCylinderField measurable_lateralCritical
    exact (Measure.isProbabilityMeasure_map_iff this.aemeasurable).2 inferInstance
  have H := charge_locGFF 2 criticalCylinder_locGFF
  rw [Measure.map_map (P47.measurable_chargedCylinder 2)
    (P47.measurable_criticalCylinderField measurable_lateralCritical)] at H
  filter_upwards [hD.1, ae_of_ae_map hm.aemeasurable
    (critical_covariance_locGFF hE H (confOnto_translate s))] with ω hω hh
  have hQ : ST2.QGamma 2 = 2 := by norm_num [ST2.QGamma]
  have he := charged_translate 2 s (criticalCylinderField ω)
  rw [hQ] at he
  dsimp only [Function.comp_apply] at hh
  rw [he, hω] at hh
  exact map_translate_inverse s _ _ hh

end CriticalFK.P51
