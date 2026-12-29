import CriticalFK.P50PathLocal
import CriticalFK.S01DefsLocalLaws
import MoT.S04L4C
import MoT.S03S2F

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S03S2 MoT.Pf.S24_N7
open scoped ENNReal NNReal Classical

namespace CriticalFK.P50
open S01

theorem mem_deleted (z : ℂ) : z ∈ points deletedPlane ↔ z ≠ 0 := by
  change z ∈ interior ({0}ᶜ : Set ℂ) ↔ z ≠ 0
  rw [isOpen_compl_singleton.interior_eq]
  rfl

theorem log_cont_deleted (X : C(ℝ, ℝ)) :
    ContinuousOn (fun z : ℂ => X (Real.log ‖z‖)) (points deletedPlane) :=
  (log_cont X).mono fun z hz => (mem_deleted z).1 hz

def fieldOf (X : C(ℝ, ℝ)) (Y : PlaneField) : CylinderField :=
  restrictField deletedPlane Y + S03F3.radFld deletedPlane X

theorem measurable_fieldOf : Measurable (Function.uncurry fieldOf) := by
  apply meas_add
  · exact (Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd
  · have hm : Measurable (S03F3.radFld deletedPlane) := by
      apply meas_reg
      · exact (continuous_eval.measurable).comp
          (measurable_fst.prodMk (Real.measurable_log.comp measurable_snd.norm))
      · exact fun X => loc_cont (log_cont_deleted X)
    exact hm.comp measurable_fst

theorem fieldOf_add_const (X : C(ℝ, ℝ)) (Y : PlaneField) (c : ℝ) :
    fieldOf (X + ContinuousMap.const ℝ c) Y = shift (fieldOf X Y) c := by
  unfold fieldOf S03F3.radFld shift
  change _ + regular deletedPlane (fun z => X (Real.log ‖z‖) + c) = _
  rw [reg_add (loc_cont (log_cont_deleted X)) (loc_cont continuousOn_const), add_assoc]

theorem fieldOf_local {V : Window} (hV : V ≤ deletedPlane) {T : ℝ}
    (hT : ∀ z ∈ points V, Real.log ‖z‖ ∈ Icc (-T) T)
    {X X' : C(ℝ, ℝ)} (hX : ∀ t ∈ Icc (-T) T, X t = X' t) (Y : PlaneField) :
    restrictField V (fieldOf X Y) = restrictField V (fieldOf X' Y) := by
  unfold fieldOf S03F3.radFld
  rw [rest_add hV, rest_add hV, rest_reg hV (loc_cont (log_cont_deleted X)),
    rest_reg hV (loc_cont (log_cont_deleted X'))]
  congr 1
  exact reg_congr fun z hz => hX _ (hT z hz)

theorem radLaw_one_eq : S03F3.radLaw 1 = muW := by
  rw [muW_eq]
  apply Measure.map_congr
  filter_upwards [mp_prj.quasiMeasurePreserving.ae W2_zero] with b hb
  have hb1 : b.1 0 = 0 := hb.1
  have hb2 : b.2.1 0 0 = 0 := hb.2
  ext t
  rw [Function.comp_apply, gc_apply (hb.1.trans hb.2.symm)]
  change Real.sqrt 1 * ((b.1 t.toNNReal - b.1 0) +
    (b.2.1 0 (-t).toNNReal - b.2.1 0 0)) = if 0 ≤ t then _ else _
  by_cases ht : 0 ≤ t
  · simp [ht, Real.toNNReal_eq_zero.mpr (neg_nonpos.mpr ht), hb1, hb2, prj]
  · simp [ht, Real.toNNReal_eq_zero.mpr (not_le.mp ht).le, hb1, hb2, prj]

theorem reference_fieldOf :
    (muW.prod lateralLaw).map (Function.uncurry fieldOf) =
      wholePlaneLaw.map (restrictField deletedPlane) := by
  obtain ⟨R, hR, hr⟩ := S03F3.radial_plane
  obtain ⟨⟨hj, hlaw⟩, -⟩ := hr (free_pinned .plane S03F1.circ_pin.1).1
  haveI : IsProbabilityMeasure (S03F3.radLaw 1) := (S03F3.radLaw_spec zero_le_one).1
  have hRlaw := congrArg (Measure.map Prod.fst) hlaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hj,
    Measure.map_fst_prod, measure_univ, one_smul] at hRlaw
  have hloc := S03F3.radFld_loc.2 zero_le_one
  rw [← hRlaw] at hloc
  have ha := ae_of_ae_map hR.aemeasurable hloc
  rw [← radLaw_one_eq]
  change ((S03F3.radLaw 1).prod (gaussField ⊤ latC)).map _ = _
  rw [← hlaw, AEMeasurable.map_map_of_aemeasurable measurable_fieldOf.aemeasurable hj]
  apply Measure.map_congr
  filter_upwards [ha] with h hh
  change restrictField deletedPlane (h - S03F3.radFld ⊤ (R h)) +
    S03F3.radFld deletedPlane (R h) = restrictField deletedPlane h
  have he : restrictField deletedPlane (S03F3.radFld ⊤ (R h)) =
      S03F3.radFld deletedPlane (R h) := rest_reg le_top (hh.locallyIntegrableOn _)
  rw [← he, ← rest_add le_top, sub_add_cancel]

theorem conf_translate (s : ℝ) :
    Conf (fun z : ℂ => (Real.exp (-s) : ℂ) * z) deletedPlane deletedPlane := by
  have ha : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  refine ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn,
    (mul_right_injective₀ ha).injOn, ?_⟩
  intro z hz
  exact (mem_deleted _).2 (mul_ne_zero ha ((mem_deleted z).1 hz))

theorem measurable_translate :
    Measurable (fun p : CylinderField × ℝ => translateCylinder p.2 p.1) := by
  exact Lib.N29_2.measurable_pullAdd_chartFamily
    (fun s : ℝ => fun z : ℂ => (Real.exp (-s) : ℂ) * z) (fun _ _ => 0)
    (fun s => (conf_translate s).diff) (fun s => (conf_translate s).inj)
    (fun s => (conf_translate s).maps)
    (fun z _ => (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)).mul_const z)
    (fun _ => continuousOn_const) (fun _ _ => measurable_const)

theorem translate_shift (s : ℝ) (h : CylinderField) (c : ℝ) :
    translateCylinder s (shift h c) = shift (translateCylinder s h) c :=
  comp_add (conf_translate s) h continuousOn_const

theorem translate_fieldOf (s : ℝ) (X : C(ℝ, ℝ)) (Y : PlaneField) :
    translateCylinder s (fieldOf X Y) =
      fieldOf (shiftC (-s) X) (S04L4.dil ⊤ (-s) Y) := by
  unfold translateCylinder fieldOf S03F3.radFld
  rw [comp_add (conf_translate s) _ (log_cont_deleted X),
    comp_rest (conf_translate s) le_top]
  have hd : Conf (fun z : ℂ => (Real.exp (-s) : ℂ) * z) ⊤ ⊤ :=
    S04L4.conf_dil .cylinder (-s)
  rw [show restrictField deletedPlane (S04L4.dil ⊤ (-s) Y) =
      S03F1.comp deletedPlane (fun z => (Real.exp (-s) : ℂ) * z) Y from
    Lib.N21_2.restrictField_pullAdd le_top hd.diff hd.inj hd.maps continuousOn_const Y]
  congr 1
  apply reg_congr
  intro z hz
  change X (Real.log ‖(Real.exp (-s) : ℂ) * z‖) = X (Real.log ‖z‖ + -s)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.log_mul (Real.exp_ne_zero _)
      (norm_ne_zero_iff.mpr ((mem_deleted z).1 hz)), Real.log_exp, add_comm]

end CriticalFK.P50
