import CriticalFK.P54Ends
import CriticalFK.P11PoleCharts
import CriticalFK.P53ConformalClass
import CriticalFK.P50Pins

/-! The end-and-one-sample chart is a multiplication chart. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01 ST2 MoT.S03S2

theorem end_marks_distinct {x : ℂ} (hx : x ≠ 0) :
    DistinctMarks ![pt 0, pt x, pole] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [pt, pole]

theorem normalizing_end_pt {x : ℂ} (hx : x ≠ 0) (z : ℂ) :
    normalizingMap ![pt 0, pt x, pole] (pt z) = pt (x * z) := by
  rw [P48.normalizingMap_eq_fractional (end_marks_distinct hx) x 0 0 1
    (by simpa using hx) (by intro i; fin_cases i <;> simp [fractional, standardMarks, pt, pole])]
  simp [fractional, pt, pole]

theorem conf_mul {U V : Window} {x : ℂ} (hx : x ≠ 0)
    (hm : MapsTo (fun z => x * z) (points V) (points U)) :
    MoT.Conf (fun z => x * z) V U :=
  ⟨(differentiable_const _ |>.mul differentiable_id).differentiableOn,
    (mul_right_injective₀ hx).injOn, hm⟩

theorem conf_mul_deleted {x : ℂ} (hx : x ≠ 0) :
    MoT.Conf (fun z => x * z) deletedPlane deletedPlane :=
  conf_mul hx fun z hz => P50.mem_deleted _ |>.mpr
    (mul_ne_zero hx ((P50.mem_deleted _).mp hz))

theorem localField_roundCylinder {q : ℝ} {h : CylinderField} {H : HMinusOne}
    (hH : RoundCylinderRep q h H) :
    restrictField deletedPlane (localField q H) = chargedCylinder q h := by
  have hl : LocallyIntegrableOn (fun z : ℂ => q * Real.log ‖z‖) (points deletedPlane) :=
    loc_cont (continuousOn_const.mul continuousOn_lognorm)
  have hc : LocallyIntegrableOn (fun z : ℂ => q * Real.log (Real.cosh (Real.log ‖z‖)))
      (points deletedPlane) := loc_cont (continuousOn_const.mul
    ((Real.continuous_cosh.comp_continuousOn continuousOn_lognorm).log
      (fun z _ => (Real.cosh_pos _).ne')))
  rw [localField, rest_add le_top,
    rest_reg le_top (loc_cont (P10.background_continuous q).continuousOn), hH,
    add_assoc, ← reg_add hc (loc_cont (P10.background_continuous q).continuousOn),
    chargedCylinder, sub_eq_add_neg, ← reg_neg hl]
  congr 1
  apply reg_congr
  intro z hz
  have he := P49.round_correction q ((P50.mem_deleted z).mp hz)
  dsimp only
  linarith

theorem endMarked_localField {x : ℂ} (hx : x ≠ 0) {ω : ShapeSample}
    (hω : RoundCylinderRep 2 (criticalCylinderField ω) (criticalCylinderState ω).1) :
    restrictField deletedPlane (localField 2 (endMarkedState (ω, pt x)).1) =
      MoT.chg 2 deletedPlane (fun z => x * z)
        (chargedCylinder 2 (criticalCylinderField ω)) := by
  have hc := conf_mul_deleted hx
  have ht := recoordinate_spec 2 (criticalCylinderState ω).1
    (normalizingMap ![pt 0, pt x, pole]) (normalizingMap_spec (end_marks_distinct hx)).1
    deletedPlane deletedPlane (fun z => x * z) hc (fun z _ => normalizing_end_pt hx z)
  rw [localField_roundCylinder hω] at ht
  have hQ : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]
  apply P11.pullAdd_of_relation hc (hc.corr_cont 2)
  have hcorr : MoT.corr 2 (fun z : ℂ => x * z) =
      (fun z => 2 * Real.log ‖deriv (fun z : ℂ => x * z) z‖) := by
    funext z
    simp only [MoT.corr, hQ]
  rw [hcorr]
  exact ht

theorem charged_mul {x : ℂ} (hx : x ≠ 0) (h : CylinderField) :
    MoT.chg 2 deletedPlane (fun z => x * z) (chargedCylinder 2 h) =
      chargedCylinder 2 (MoT.S03F1.comp deletedPlane (fun z => x * z) h) := by
  have hc := conf_mul_deleted hx
  have he : chargedCylinder 2 h =
      h + regular deletedPlane (fun z => -(2 * Real.log ‖z‖)) := by
    rw [chargedCylinder, sub_eq_add_neg, reg_neg (g := fun z : ℂ => 2 * Real.log ‖z‖)
      (loc_cont (continuousOn_const.mul continuousOn_lognorm))]
  rw [he, chg_eq 2 hc, comp_add hc _ (u := fun z : ℂ => -(2 * Real.log ‖z‖))
      (continuousOn_const.mul continuousOn_lognorm).neg,
    add_assoc, ← reg_add (f := fun z : ℂ => -(2 * Real.log ‖x * z‖))
      (g := MoT.corr 2 (fun z : ℂ => x * z))
      (loc_cont ((show ContinuousOn (fun z : ℂ => -(2 * Real.log ‖z‖)) (points deletedPlane) from
        (continuousOn_const.mul continuousOn_lognorm).neg).comp hc.diff.continuousOn hc.maps))
      (loc_cont (hc.corr_cont 2)), chargedCylinder, sub_eq_add_neg,
    ← reg_neg (g := fun z : ℂ => 2 * Real.log ‖z‖)
      (loc_cont (continuousOn_const.mul continuousOn_lognorm))]
  congr 1
  apply reg_congr
  intro z hz
  have hd : deriv (fun z : ℂ => x * z) z = x := by
    simpa using ((hasDerivAt_id z).const_mul x).deriv
  change -(2 * Real.log ‖x * z‖) + MoT.Q 2 *
    Real.log ‖deriv (fun z : ℂ => x * z) z‖ = -(2 * Real.log ‖z‖)
  rw [hd, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hx)
      (norm_ne_zero_iff.mpr ((P50.mem_deleted z).mp hz))]
  norm_num [MoT.Q, QuantumZipper.Qc]
  ring

theorem mul_translate_cancel {x : ℂ} (hx : x ≠ 0) (s : ℝ) (h : CylinderField) :
    MoT.S03F1.comp deletedPlane (fun z => ((Real.exp s : ℂ) * x) * z)
      (translateCylinder s h) =
      MoT.S03F1.comp deletedPlane (fun z => x * z) h := by
  have ha : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
  unfold translateCylinder MoT.S03F1.comp
  rw [Lib.N4_6FieldCompose.pullAdd_comp
    (P50.conf_translate s).diff (P50.conf_translate s).inj (P50.conf_translate s).maps
    continuousOn_const
    (conf_mul_deleted (mul_ne_zero ha hx)).diff
    (conf_mul_deleted (mul_ne_zero ha hx)).inj
    (conf_mul_deleted (mul_ne_zero ha hx)).maps continuousOn_const]
  simp only [zero_add]
  congr 1
  funext z
  simp only [Function.comp_apply]
  rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one,
    one_mul]

end CriticalFK.P54
