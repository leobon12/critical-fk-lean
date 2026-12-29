import CriticalFK.P607Integrals

/-! P607: the marked half-plane is the area-marked disk, with a uniform second length label. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P607
open S04 S41 S49
attribute [local irreducible] centered pointField halfTest halfAM goodSet fineSet goodBead
attribute [local irreducible] P467.nrmB P467.nrm P281.mvD S41.markedField

theorem sideLens_nrm {h : HField} (hh : h ∈ P467.G0) :
    sideLens 2 (P467.nrm h) = sideLens 2 h :=
  Prod.ext (congrArg ENNReal.toReal (P467.len_nrm hh .left))
    (congrArg ENNReal.toReal (P467.len_nrm hh .right))

theorem root_integral_disc {l : ℝ} (hl : 0 < l)
    {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) (b : ℝ) :
    ∫⁻ d, rootedTest F b d ∂S05.K 2 l = ∫⁻ h, F (h,b) ∂discLaw 2 l := by
  let T : Bead 2 → ℝ≥0∞ := fun d => halfTest F b (P467.nrmB d)
  have mT : Measurable T := (measurable_halfTest hF).comp
    (P467.measurable_nrmB.prodMk measurable_const)
  symm
  calc
    _ = ∫⁻ h, halfTest F b h ∂diskHalfLaw 2 l := (halfTest_disk_integral hl hF b).symm
    _ = ∫⁻ h, T (Bead.of 2 h) ∂diskHalfLaw 2 l := by
      apply lintegral_congr_ae
      filter_upwards [disk_goodSet hl] with h hh
      dsimp only [T]
      rw [P467.nrmB_of]
      exact (halfTest_nrm hF b (goodSet_area hh) (goodSet_G0 hh)).symm
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ d, T (Bead.of 2 (P281.mvD 2 d))
        ∂prescribedTargetLaw 2 l t := P281.disk_presc P149.local_chaos hl mT
    _ = ∫⁻ _t in Ioo (0 : ℝ) 1, ∫⁻ d, rootedTest F b d ∂S05.K 2 l := by
      apply lintegral_congr_ae
      filter_upwards [prescribed_goodSet hl, ae_restrict_mem measurableSet_Ioo] with t hg ht
      exact normalized_prescribed hl ht hg hF (L := fun _ => b) b (ae_of_all _ fun _ => rfl)
    _ = _ := by simp

theorem halfTest_disk_split {l : ℝ} (hl : 0 < l)
    {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, halfTest F (sideLens 2 h).2 h ∂diskHalfLaw 2 l =
      ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ h, F (h,l*t) ∂discLaw 2 l := by
  let L : Bead 2 → ℝ := fun d => (sideLens 2 (P467.nrmB d)).2
  let T : Bead 2 → ℝ≥0∞ := fun d => halfTest F (L d) (P467.nrmB d)
  have mL : Measurable L := (P281.measurable_sideLens 2).snd.comp P467.measurable_nrmB
  have mT : Measurable T := (measurable_halfTest hF).comp (P467.measurable_nrmB.prodMk mL)
  calc
    _ = ∫⁻ h, T (Bead.of 2 h) ∂diskHalfLaw 2 l := by
      apply lintegral_congr_ae
      filter_upwards [disk_goodSet hl] with h hh
      dsimp only [T, L]
      rw [P467.nrmB_of, sideLens_nrm (goodSet_G0 hh),
        halfTest_nrm hF _ (goodSet_area hh) (goodSet_G0 hh)]
    _ = ∫⁻ t in Ioo (0 : ℝ) 1, ∫⁻ d, T (Bead.of 2 (P281.mvD 2 d))
        ∂prescribedTargetLaw 2 l t := P281.disk_presc P149.local_chaos hl mT
    _ = _ := by
      apply lintegral_congr_ae
      filter_upwards [prescribed_goodSet hl, ae_restrict_mem measurableSet_Ioo] with t hg ht
      have hp : (l*t,l*(1-t)) ∈ F04.positiveQuadrant :=
        ⟨mul_pos hl ht.1, mul_pos hl (sub_pos.2 ht.2)⟩
      have hm := P467.marked_lens hp
      rw [J_split hl t] at hm
      have he : ∀ᵐ d ∂prescribedTargetLaw 2 l t, L (Bead.of 2 (P281.mvD 2 d)) = l*t := by
        filter_upwards [hg, hm, P281.presc_marks P430.disk_limit (Or.inr rfl) hl ht] with d hd hd' hm'
        dsimp only [L]
        rw [← P281.marked_bead hm', P467.nrmB_of, sideLens_nrm (goodSet_G0 hd), hd'.2]
      exact (normalized_prescribed hl ht hg hF (L := L) (l*t) he).trans
        (root_integral_disc hl hF (l*t))

theorem E2_marks_of : CriticalFK.S49.E2_marks := by
  refine ⟨marked_chart_aemeasurable, fun F hF => ?_⟩
  have mH : Measurable (fun h : HField => halfTest F (sideLens 2 h).2 h) :=
    (measurable_halfTest hF).comp
      (measurable_id.prodMk (P281.measurable_sideLens 2).snd)
  rw [marked_integral hF, P430.D2_int mH]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  dsimp only
  rw [halfTest_disk_split hl hF]
  have hc : ENNReal.ofReal l⁻¹ = ENNReal.ofReal (l ^ (-2 : ℝ)) * ENNReal.ofReal l := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hl.le _)]
    congr 1
    rw [Real.rpow_neg hl.le, Real.rpow_two]
    field_simp
  rw [hc, mul_assoc]
  congr 1
  exact P281.scale_int hl (fun b => ∫⁻ h, F (h,b) ∂discLaw 2 l)

end CriticalFK.P607
#print axioms CriticalFK.P607.E2_marks_of
