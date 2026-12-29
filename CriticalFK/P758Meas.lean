import CriticalFK.P621Disk
import CriticalFK.P601Basic
import CriticalFK.P230Law
import CriticalFK.P91Length

/-! P758: joint measurability of the relative length of an arc and of the rescaling of disk states. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P758
open S04 S49
attribute [local irreducible] chg P607.centered P607.pointField

theorem turn_eq (ν : Measure ℂ) (x y : ℂ) : lengthTurn ν x y = (lengthProbability ν (initialArc x (turn x y))).toReal := by
  unfold lengthTurn lengthProbability
  rw [Measure.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The relative length of the arc from `x` is jointly measurable in the measure and the second point. -/
theorem measurable_lengthTurn (x : ℂ) : Measurable fun p : FiniteMeasure ℂ × ℂ => lengthTurn (p.1 : Measure ℂ) x p.2 := by
  let S : Set ((FiniteMeasure ℂ × ℂ) × ℂ) := {q | q.2 ∈ boundaryCircle ∧ turn x q.2 < turn x q.1.2}
  have mS : MeasurableSet S := (measurable_snd P91.measurableSet_circle).inter
    (measurableSet_lt ((P91.measurable_turn_right x).comp measurable_snd) ((P91.measurable_turn_right x).comp measurable_fst.snd))
  let κ : Kernel (FiniteMeasure ℂ × ℂ) ℂ := P91.lenKer.comap Prod.fst measurable_fst
  have h : Measurable fun p : FiniteMeasure ℂ × ℂ => κ p (Prod.mk p ⁻¹' S) := Kernel.measurable_kernel_prodMk_left mS
  have e : (fun p : FiniteMeasure ℂ × ℂ => lengthTurn (p.1 : Measure ℂ) x p.2) = fun p => (κ p (Prod.mk p ⁻¹' S)).toReal :=
    funext fun p => turn_eq _ _ _
  rw [e]
  exact h.ennreal_toReal

theorem measurable_resc_joint : Measurable fun p : ℝ × DiskState => P230.resc p.1 p.2 := by
  have hf : Measurable P230.fac := (Real.measurable_exp).real_toNNReal
  have hs : Measurable fun p : ℝ≥0 × FiniteMeasure ℂ => p.1 • p.2 := by
    refine Measurable.subtype_mk ?_
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    exact measurable_fst.coe_nnreal_ennreal.mul (((Measure.measurable_coe hA).comp measurable_subtype_coe).comp measurable_snd)
  refine Measurable.prodMk ?_ (Measurable.prodMk ?_ ?_)
  · exact Lib.N25_2.measurable_shiftMap.comp (measurable_snd.fst.prodMk measurable_fst)
  · exact hs.comp ((hf.comp (measurable_fst.const_mul 2)).prodMk measurable_snd.snd.fst)
  · exact hs.comp ((hf.comp measurable_fst).prodMk measurable_snd.snd.snd)

/-- The perimeter of a state. -/
def len (D : DiskState) : ℝ := ((D.2.2 : Measure ℂ) univ).toReal

theorem measurable_len : Measurable len := (P91.measurable_mass.comp measurable_snd.snd).ennreal_toReal

theorem label_turn {ν : Measure ℂ} {l : ℝ} (hl : 0 < l) (H : CircleLength ν l) {y : ℂ} (hy : ‖y‖ = 1) :
    boundaryLabel ν 1 (lengthTurn ν 1 y) = y := by
  rw [P91.coord_eq hl H]
  exact P91.label_cdf_turn hl H (show ‖(1 : ℂ)‖ = 1 from norm_one) hy

theorem measurable_farEnd : Measurable farEnd := by unfold farEnd; fun_prop

/-- A total measurable version of `discOf`. -/
def disc (d : DiskState × ℂ) : PField := P607.centered 2 (S05.unitField 2 d.1) d.2 (-1)

theorem measurable_disc : Measurable disc :=
  (P607.measurable_centered 2).comp (((P104.measurable_unitField 2).comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))

theorem disc_eq (d : DiskState × ℂ) (hz : ‖d.2‖ < 1) : disc d = discOf 2 d := P607.centered_discOf 2 d hz

/-- A total measurable version of the code. -/
def code (d : DiskState × ℂ) : ℝ × PField := (lengthTurn (finiteVersion (circleLen 2 (disc d)) : Measure ℂ) 1 (farEnd d.2), disc d)

theorem measurable_code : Measurable code :=
  ((measurable_lengthTurn 1).comp (((P91.measurable_finiteVersion.comp P601.measurable_circleLen).comp measurable_disc).prodMk
    (measurable_farEnd.comp measurable_snd))).prodMk measurable_disc

theorem code_eq {d : DiskState × ℂ} (hz : ‖d.2‖ < 1) {l : ℝ} (H : CircleLength (circleLen 2 (discOf 2 d)) l) :
    P621.diskCode d = code d := by
  have := P91.CircleLength.finite H
  unfold P621.diskCode code
  rw [disc_eq d hz, P91.finiteVersion_coe]

end CriticalFK.P758
