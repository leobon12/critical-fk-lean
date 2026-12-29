import CriticalFK.P1001Outline
import CriticalFK.P1001Charts

/-! The field calculation retains the original total perimeter. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P1001
open S49 ST3 P719

theorem measurable_fieldMean {F : ℝ × PField → ℝ≥0∞} (hF : Measurable F) :
    Measurable (fieldMean F) :=
  P607.measurable_finite_integral P607.measurable_halfAM
    (hF.comp ((P888.measurable_total.comp measurable_fst).prodMk measurable_fieldView))

theorem disk_total {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂S04.diskHalfLaw 2 l, total h = l := by
  rw [P110.half_eq]
  apply (ae_map_iff (P91.measurable_ofStrip 2).aemeasurable
    (measurableSet_eq_fun P888.measurable_total measurable_const)).2
  filter_upwards [P110.strip_good P430.disk_limit (Or.inr rfl) hl] with H hH
  dsimp only [total]
  rw [P281.sideLens_eq le_rfl hl hH]
  dsimp only
  ring

theorem fields_of : Fields := by
  intro F hF
  rw [P430.D2_int (measurable_fieldMean hF)]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro l hl
  dsimp only
  congr 1
  calc
    _ = ∫⁻ h, P607.halfTest (fun q => F (l, q.1)) 0 h ∂S04.diskHalfLaw 2 l := by
      apply lintegral_congr_ae
      filter_upwards [disk_total hl] with h hh
      dsimp only [fieldMean]
      rw [hh]
    _ = _ := P607.halfTest_disk_integral hl
      (hF.comp (measurable_const.prodMk measurable_fst)) 0

end CriticalFK.P1001
#print axioms CriticalFK.P1001.fields_of
