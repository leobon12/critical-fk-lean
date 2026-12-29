import CriticalFK.P46ChartReads
import CriticalFK.P51CylinderCovariance
import CriticalFK.P49CenteredScalar

/-! Independent cylinder translation cancels after normalization by the same marks. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P46
open ST2 S01

def dilationCoefficients (s : ℝ) : Coefficients :=
  ⟨(((Real.exp s : ℂ), 0), (0, 1)), by
    simpa using Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero s)⟩

def dilation (s : ℝ) : Sphere ≃ₜ Sphere := coefficientMap (dilationCoefficients s)

theorem dilation_mobius (s : ℝ) : IsMobius (dilation s) :=
  coefficientMap_mobius _

theorem dilation_pt (s : ℝ) (z : ℂ) :
    dilation s (pt z) = pt ((Real.exp s : ℂ) * z) := by
  simp [dilation, coefficientMap_values, dilationCoefficients, P10.frac_pt,
    P10.mobiusLocal]

theorem dilation_pole (s : ℝ) : dilation s pole = pole := by
  simp [dilation, coefficientMap_values, dilationCoefficients, P10.frac_pole]

theorem dilation_neg_apply (s : ℝ) (z : Sphere) :
    dilation (-s) (dilation s z) = z := by
  induction z using OnePoint.rec with
  | infty => exact (congrArg (dilation (-s)) (dilation_pole s)).trans (dilation_pole (-s))
  | coe z =>
    change dilation (-s) (dilation s (pt z)) = pt z
    rw [dilation_pt, dilation_pt]
    congr 1
    simpa only [neg_neg] using P51.translate_inverse (-s) z

theorem measurable_dilationCoefficients : Measurable dilationCoefficients := by
  apply Measurable.subtype_mk
  exact ((Complex.measurable_ofReal.comp Real.measurable_exp).prodMk measurable_const).prodMk
    (measurable_const.prodMk measurable_const)

theorem measurable_translatedRound : Measurable (fun x : HMinusOne × ℝ =>
    recoordinate 2 x.1 (dilation (-x.2))) := by
  have hm : Measurable (fun x : HMinusOne × ℝ =>
      (x.1, dilationCoefficients (-x.2))) :=
    measurable_fst.prodMk (measurable_dilationCoefficients.comp measurable_snd.neg)
  have hq : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  convert (measurable_coefficient_recoordinate 2).comp hm using 1
  funext x
  change recoordinate 2 x.1 (coefficientMap (dilationCoefficients (-x.2))) =
    recoordinate (MoT.Q 2) x.1 (coefficientMap (dilationCoefficients (-x.2)))
  rw [hq]

theorem translatedRound_charged {h : CylinderField} {H : HMinusOne}
    (hH : RoundCylinderRep 2 h H) (s : ℝ) :
    restrictField deletedPlane (localField 2 (recoordinate 2 H (dilation (-s)))) =
      chargedCylinder 2 (translateCylinder s h) := by
  rw [recoordinate_chg H _ (dilation_mobius (-s)) (P50.conf_translate s)
    (fun z _ => dilation_pt (-s) z), P49.localField_round_rep hH]
  have he := P51.charged_translate 2 s h
  simpa only [ST2.QGamma, QuantumZipper.Qc, show (2 : ℝ) / 2 + 2 / 2 = 2 by norm_num]
    using he

theorem normalized_translation_cancel (H : HMinusOne) (s : ℝ)
    (p : Fin 3 → Sphere) (hp : DistinctMarks p) :
    recoordinate 2 (recoordinate 2 H (dilation (-s)))
        (normalizingMap (fun i => dilation s (p i))) =
      recoordinate 2 H (normalizingMap p) := by
  rw [recoordinate_comp H _ _ (dilation_mobius (-s)) (normalizingMap_mobius _),
    normalizingMap_comp _ (dilation_mobius s) hp]
  congr 1
  ext z
  exact dilation_neg_apply s _

end CriticalFK.P46
