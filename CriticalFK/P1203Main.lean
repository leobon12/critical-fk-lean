import CriticalFK.P1203Limit
import CriticalFK.P1203Joint

/-! P1203: from the counted walls to almost every fibre (`P1140.Gap5`). -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory LQGMetric
open IGBlueprint hiding Wall
open InteractingSLE.GFF (testIncl coe_testIncl)
open scoped Classical ENNReal
namespace CriticalFK.P1203
open S10 P801 P1086 P1140 P202 P209

theorem ae_fst_valid {p : Bool} {Q : Measure WallSample} (h : Inputs p Q) {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) {E : Set S10.Wall}
    (hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) : ∀ᵐ W ∂(carpetJoint Q E s).fst, W.Valid := by
  let := carpetJoint_finite hf s
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P223.layer_standardBorel
  have : StandardBorelSpace PlaneField := standardBorelSpace_distOn _
  have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hr := hm.restrict (s := Prod.snd ⁻¹' E)
  have h1 : ∀ᵐ y ∂carpetJoint Q E s, y.1.Valid := by
    unfold carpetJoint
    rw [Measure.map_congr hr.ae_eq_mk]
    refine ThickPoints.Ha.ae_map_of_ae hr.measurable_mk ?_
    filter_upwards [ae_restrict_of_ae (ae_valid_wall h), hr.ae_eq_mk] with x hx he
    rw [← he]; exact hx
  exact ThickPoints.Ha.ae_map_of_ae measurable_fst h1

/-- **From the counted walls to almost every fibre.** -/
theorem Gap5_of : CriticalFK.P1140.Gap5 := by
  intro p Q h hm s hP E hE hf
  let := carpetJoint_finite hf s
  have := P223.layer_standardBorel
  have h1 : ∀ᵐ W ∂(carpetJoint Q E s).fst, ∀ q, ∀ B : Set Layer, MeasurableSet B →
      ∫ y in Prod.snd ⁻¹' B, (pr ⁻¹' Offs s (P1112.core q)).indicator (dfct s (P1112.core q)) (W, y)
        ∂carpetKernel Q E s W = 0 := by
    refine ae_all_iff.2 fun q => ?_
    have hO : MeasurableSet (pr ⁻¹' Offs s (P1112.core q)) := measurable_pr (measurableSet_offs s _)
    refine ae_fibre_zero (M := 2) measurable_snd ((measurable_dfct s _).indicator hO)
      (fun y => (norm_indicator_le_norm_self _ _).trans (norm_dfct s _ y)) fun C B hC hB => ?_
    rw [carpetKernel_joint, setIntegral_indicator hO]
    exact joint_zero h (hm s) hP hE hf (P1112.core q) (C := C ×ˢ B ∩ Offs s (P1112.core q))
      ((hC.prod hB).inter (measurableSet_offs s _)) inter_subset_right
  filter_upwards [h1, ae_fst_valid h (hm s) hf] with W hW hv B hB φ hd
  have hU := sideWindow_adm hv s
  have key := all_tests hU (κ := carpetKernel Q E s W) (fun q B' hB' hs => by
    rw [← hW q B' hB']
    refine setIntegral_congr_fun (measurable_snd hB') fun y hy => ?_
    have h2 : tsupport (P1112.core q : ℂ → ℝ) ⊆ points (offL (sw s W) y.2) := by
      rw [sw_eq hv]; exact hs _ hy
    have h3 : (W, y) ∈ pr ⁻¹' Offs s (P1112.core q) := h2
    show _ = (pr ⁻¹' Offs s (P1112.core q)).indicator (dfct s (P1112.core q)) (W, y)
    rw [indicator_of_mem h3]
    unfold dfct
    rw [cap_eq (LP_one hv _ (h2.trans (offL_le _ _))), LP_vl hv]) φ hB hd
  have hrm : Measurable fun y : PlaneField × Layer => (restrictField (sideWindow W s) y.1, y.2) :=
    ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk measurable_snd
  have hφ : ∀ T : PlaneField, restrictField (sideWindow W s) T φ = T (testIncl (sideWindow W s) ⊤ φ) :=
    fun T => by rw [Lib.N25_2.restrictField_eq le_top]; rfl
  have hc : Measurable fun y : Fld (sideWindow W s) × Layer => cis (y.1 φ) :=
    Lib.N27_1Fin.cis_cont.measurable.comp ((measurable_distOn_apply φ).comp measurable_fst)
  have hl : Measurable fun y : Fld (sideWindow W s) × Layer => vl (sideWindow W s) y.2 φ :=
    (measurable_vl φ).comp measurable_snd
  have e : ∀ A : Layer, charGaussian (∫ z, layerMean (sideWindow W s) A z * φ z)
      (greenCov (points (sideWindow W s) \ A.trace) φ φ) = vl (sideWindow W s) A φ := fun A => by
    unfold vl; rw [points_offL]
  simp only [e]
  unfold carpetFibre
  rw [setIntegral_map (measurable_snd hB) hc.aestronglyMeasurable hrm.aemeasurable,
    setIntegral_map (measurable_snd hB) hl.aestronglyMeasurable hrm.aemeasurable]
  simp only [hφ]
  rw [integral_sub, sub_eq_zero] at key
  · exact key
  · exact Integrable.of_bound (Lib.N27_1Fin.cis_cont.measurable.comp
      ((measurable_distOn_apply _).comp measurable_fst)).aestronglyMeasurable 1
      (ae_of_all _ fun y => (Lib.N27_1Fin.norm_cis_one _).le)
  · exact Integrable.of_bound ((measurable_vl φ).comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun y => vl_norm hU y.2 φ)

#print axioms Gap5_of
end CriticalFK.P1203
