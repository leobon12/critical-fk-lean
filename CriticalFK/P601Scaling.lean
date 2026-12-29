import CriticalFK.P601Basic
import CriticalFK.P230Law

/-! P601: adding a constant scales the area-marked disk law by area. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P601
open S04 S49
attribute [local irreducible] chg P607.centered P607.pointField

theorem centered_shift (h : S04.DiskField) {z : ℂ} (hz : ‖z‖ < 1) (c : ℝ) :
    P607.centered 2 (shift h c) z (-1) = shift (P607.centered 2 h z (-1)) c := by
  rw [P607.centered_rootMap 2 _ hz, P607.centered_rootMap 2 _ hz]
  exact S08J.chg_shift (P607.conf_rootMap hz) h c

theorem unit_resc (d : DiskState) (c : ℝ) :
    S05.unitField 2 (P230.resc c d) = shift (S05.unitField 2 d) c :=
  S08J.chg_shift P104.conf_strip d.1 c

theorem markTest_resc {G : PField → ℝ≥0∞} (d : DiskState) (c : ℝ)
    (hd : ∀ᵐ z ∂(d.2.1 : Measure ℂ), ‖z‖ < 1) :
    markTest G (P230.resc c d) = ENNReal.ofReal (Real.exp (2*c)) *
      markTest (fun h => G (shift h c)) d := by
  unfold markTest
  have he : ((P230.resc c d).2.1 : Measure ℂ) =
      ENNReal.ofReal (Real.exp (2*c)) • (d.2.1 : Measure ℂ) :=
    FiniteMeasure.toMeasure_smul _ _
  rw [he, lintegral_smul_measure, smul_eq_mul]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hd] with z hz
  rw [unit_resc, centered_shift _ hz]

theorem disc_scaling {l : ℝ} (hl : 0 < l) {s : ℝ} (hs : 0 < s) :
    discLaw 2 (s*l) = ENNReal.ofReal (s^2) •
      (discLaw 2 l).map (fun h => shift h (Real.log s)) := by
  have hc : Real.exp (2*Real.log s) = s^2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hs, pow_two]
  have he : diskLaw 2 (s*l) = (diskLaw 2 l).map (P230.resc (Real.log s)) := by
    simpa only [S04.criticalDisk, Real.exp_log hs] using
      P230.criticalDisk_resc P430.disk_limit hl (Real.log s)
  apply Measure.ext_of_lintegral
  intro G hG
  have hGs : Measurable (fun h : PField => G (shift h (Real.log s))) :=
    hG.comp (P230.measurable_shift_const _)
  rw [lintegral_smul_measure, smul_eq_mul,
    lintegral_map hG (P230.measurable_shift_const _), disc_integral (mul_pos hs hl) hG,
    he, lintegral_map (measurable_markTest hG) (P230.measurable_resc _),
    disc_integral hl hGs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards [P607.disk_area_inside hl] with d hd
  rw [markTest_resc d _ hd, hc]

#print axioms disc_scaling
end CriticalFK.P601
