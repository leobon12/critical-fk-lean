import CriticalFK.P342Defs
import CriticalFK.P50Pins
import CriticalFK.P44CouplingFields
import CriticalFK.P49Radial
import MoT.S15O3E
import QLE.GbReg
import CriticalFK.P200Field

/-! P342: the repaired gauge field is measurable, and away from its finite end it is the translated critical cylinder field. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P342
open S15 MoT.S03S2

theorem rest_sub {U V : Window} (h : V ≤ U) (a b : Fld U) :
    restrictField V (a - b) = restrictField V a - restrictField V b := by
  refine fext fun φ => ?_
  change _ = restrictField V a φ - restrictField V b φ
  rw [MoT.S03F1.restrict_eval h, MoT.S03F1.restrict_eval h, MoT.S03F1.restrict_eval h]; rfl

theorem meas_sub {S : Type} [MeasurableSpace S] {W : Window} {a b : S → Fld W} (ha : Measurable a) (hb : Measurable b) :
    Measurable fun s => a s - b s :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    (Lib.N2_3R.measurable_fld_iff.1 ha φ).sub (Lib.N2_3R.measurable_fld_iff.1 hb φ)

theorem log_cont {U : Window} {w : ℂ} (h : w ∉ points U) :
    ContinuousOn (fun z : ℂ => 2 * Real.log ‖z - w‖) (points U) := by
  refine continuousOn_const.mul (ContinuousOn.log (by fun_prop) fun z hz => ?_)
  rw [norm_ne_zero_iff, sub_ne_zero]
  rintro rfl; exact h hz

theorem conf_sub {U V : Window} (w : ℂ) (h : ∀ z ∈ points U, z - w ∈ points V) : MoT.Conf (fun z : ℂ => z - w) U V :=
  ⟨by fun_prop, fun x _ y _ h => sub_left_inj.1 h, h⟩

theorem conf_mul (s : ℝ) : MoT.Conf (fun z : ℂ => (Real.exp (-s) : ℂ) * z) ⊤ ⊤ :=
  ⟨by fun_prop, (mul_right_injective₀ (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _))).injOn, fun _ _ => trivial⟩

theorem comp_sub {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) (h : Fld U) {u : ℂ → ℝ} (hu : ContinuousOn u (points U)) :
    MoT.S03F1.comp V f (h - regular U u) = MoT.S03F1.comp V f h - regular V fun z => u (f z) := by
  have hc : ContinuousOn (fun z => u (f z)) (points V) := hu.comp hf.diff.continuousOn hf.maps
  have h1 := comp_add hf h (u := fun z => -u z) hu.neg
  rw [reg_neg (loc_cont hu), reg_neg (loc_cont hc)] at h1
  simpa only [sub_eq_add_neg] using h1

theorem log_loc : LocallyIntegrableOn (fun z : ℂ => 2 * Real.log ‖z‖) (points ⊤) := by
  have h : MoT.S06O2.GoodPath fun t : ℝ => 2 * t := by
    refine ⟨by fun_prop, 2, by norm_num, fun t => ?_⟩
    rw [abs_mul, abs_two]
    have := abs_nonneg t
    nlinarith [sq_nonneg |t|, pow_nonneg this 3, mul_nonneg this this]
  exact MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := ⊤) h)

theorem rest_planeShape {ω : S01.ShapeSample} (hω : MoT.S06O2.GoodPath (S01.radialDeficit 0 ω)) :
    restrictField deletedPlane (planeShape ω) = S01.cylinderShape 0 ω := by
  unfold planeShape S01.cylinderShape S01.lateralField
  rw [rest_sub le_top, rest_reg le_top (MoT.S15O3.L2On.loc (MoT.S15O3.l2_path (U := ⊤) hω))]

/-- The field in the coordinate z - w, in terms of a cylinder field h. -/
def moveTo (U : Window) (w : ℂ) (h : S01.CylinderField) : Fld U :=
  MoT.S03F1.comp U (fun z => z - w) h - regular U (fun z => 2 * Real.log ‖z - w‖)

/-- Away from the finite end the repaired field is the critical cylinder field with its height and position. -/
theorem rest_gauge {U : Window} {ω : GaugeSample} (hω : MoT.S06O2.GoodPath (S01.radialDeficit 0 ω.1.1.1.1))
    (hw : gaugeEnd ω ∉ points U) : restrictField U (gaugeField ω) =
      moveTo U (gaugeEnd ω) (S01.translateCylinder ω.1.1.1.2 (shift (S01.cylinderShape 0 ω.1.1.1.1) ω.1.1.2)) := by
  have ht : MoT.Conf (fun z : ℂ => z - gaugeEnd ω) ⊤ ⊤ := conf_sub _ fun _ _ => trivial
  have hd : MoT.Conf (fun z : ℂ => z - gaugeEnd ω) U deletedPlane := conf_sub _ fun z hz => by
    rw [P50.mem_deleted, sub_ne_zero]; rintro rfl; exact hw hz
  have hr : ∀ h : PlaneField, restrictField U (MoT.S03F1.comp ⊤ (fun z : ℂ => z - gaugeEnd ω) h) =
      MoT.S03F1.comp U (fun z : ℂ => z - gaugeEnd ω) h := fun h =>
    Lib.N21_2.restrictField_pullAdd le_top ht.diff ht.inj ht.maps continuousOn_const h
  have hm : restrictField deletedPlane (MoT.S03F1.comp ⊤ (fun z : ℂ => (Real.exp (-ω.1.1.1.2) : ℂ) * z) (planeShape ω.1.1.1.1)) =
      S01.translateCylinder ω.1.1.1.2 (S01.cylinderShape 0 ω.1.1.1.1) := by
    rw [← rest_planeShape hω, S01.translateCylinder, comp_rest (P50.conf_translate _) le_top]
    exact Lib.N21_2.restrictField_pullAdd le_top (conf_mul _).diff (conf_mul _).inj (conf_mul _).maps continuousOn_const _
  have hL : ContinuousOn (fun z : ℂ => 2 * Real.log ‖z‖) (points deletedPlane) := by
    have h := log_cont (U := deletedPlane) (w := 0) fun h => (P50.mem_deleted 0).1 h rfl
    simpa only [sub_zero] using h
  unfold gaugeField moveTo
  rw [hr, ← comp_rest hd le_top, rest_sub le_top, rest_reg le_top log_loc, P50.restrict_shift le_top, hm,
    comp_sub hd _ hL, P50.translate_shift]

theorem measurable_planeShape : Measurable planeShape := by
  have h : Measurable fun p : S01.ShapeSample × ℂ => S01.radialDeficit 0 p.1 (Real.log ‖p.2‖) :=
    P44.measurable_radialDeficit.comp (measurable_const.prodMk (measurable_fst.prodMk
      (Real.measurable_log.comp measurable_snd.norm)))
  exact meas_sub measurable_snd.snd (QLE.Gb.measurable_regular (W := ⊤) h)

theorem measurable_gaugeField : Measurable gaugeField := by
  have h1 : Measurable fun p : PlaneField × ℝ =>
      MoT.S03F1.comp ⊤ (fun z : ℂ => (Real.exp (-p.2) : ℂ) * z) p.1 :=
    Lib.N29_2.measurable_pullAdd_chartFamily (fun s : ℝ => fun z : ℂ => (Real.exp (-s) : ℂ) * z) (fun _ _ => 0)
      (fun s => (conf_mul s).diff) (fun s => (conf_mul s).inj) (fun s => (conf_mul s).maps)
      (fun z _ => (Complex.measurable_ofReal.comp (Real.measurable_exp.comp measurable_neg)).mul_const z)
      (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  have ht : ∀ w : ℂ, MoT.Conf (fun z : ℂ => z - w) ⊤ ⊤ := fun w => conf_sub w fun _ _ => trivial
  have h2 : Measurable fun p : PlaneField × ℂ => MoT.S03F1.comp ⊤ (fun z : ℂ => z - p.2) p.1 :=
    Lib.N29_2.measurable_pullAdd_chartFamily (fun w : ℂ => fun z : ℂ => z - w) (fun _ _ => 0)
      (fun w => (ht w).diff) (fun w => (ht w).inj) (fun w => (ht w).maps)
      (fun z _ => measurable_const.sub measurable_id) (fun _ => continuousOn_const) (fun _ _ => measurable_const)
  have g1 : Measurable fun ω : GaugeSample => planeShape ω.1.1.1.1 := measurable_planeShape.comp measurable_fst.fst.fst.fst
  have g2 : Measurable fun ω : GaugeSample => ω.1.1.1.2 := measurable_fst.fst.fst.snd
  have g3 : Measurable fun ω : GaugeSample => ω.1.1.2 := measurable_fst.fst.snd
  have g4 : Measurable gaugeEnd := measurable_fst.snd
  have mS : Measurable fun p : PlaneField × ℝ => shift p.1 p.2 := Lib.N25_2.measurable_shiftMap
  have k1 := h1.comp (g1.prodMk g2)
  have k2 := mS.comp (k1.prodMk g3)
  have k3 := meas_sub k2 (measurable_const (a := regular (⊤ : Window) (fun z => 2 * Real.log ‖z‖)))
  exact h2.comp (k3.prodMk g4)

theorem measurable_gaugePair (U : Window) : Measurable (gaugePair U) :=
  ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_gaugeField).prodMk
    ((P200.Aux.measurable_part U).comp measurable_snd)

theorem measurable_moveTo {U : Window} {w : ℂ} (hw : w ∉ points U) : Measurable (moveTo U w) := by
  have hd : MoT.Conf (fun z : ℂ => z - w) U deletedPlane := conf_sub _ fun z hz => by
    rw [P50.mem_deleted, sub_ne_zero]; rintro rfl; exact hw hz
  exact meas_sub (MoT.S03F1.measurable_comp hd) measurable_const

end CriticalFK.P342
