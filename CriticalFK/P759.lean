import CriticalFK.P621Plan
import CriticalFK.P607Marks
import CriticalFK.P601Critical
import CriticalFK.P601Basic
import CriticalFK.P281Disk

/-! P759: the law of the code of a marked disk (`P621.Gap2`). The length label of the far end is the relative length of the right ray
of the half-plane; `P607.halfTest_disk_split` says that it is uniform and independent of the field seen from the mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P759
open S04 S49
attribute [local irreducible] chg P607.centered P607.pointField

/-! ### The label of the far end -/

theorem farEnd_norm {z : ℂ} (hz : ‖z‖ < 1) : ‖farEnd z‖ = 1 := by
  have h1 : 1 + z ≠ 0 := P607.plus_ne hz
  have h2 : 1 - z ≠ 0 := by
    have := P607.plus_ne (z := -z) (by simpa using hz)
    rwa [← sub_eq_add_neg] at this
  have e1 : ‖1 + star z‖ = ‖1 + z‖ := by rw [← norm_star (1 + z)]; simp
  have e2 : ‖1 - star z‖ = ‖1 - z‖ := by rw [← norm_star (1 - z)]; simp
  unfold farEnd
  rw [norm_div, norm_neg, norm_mul, norm_mul, e1, e2, mul_comm]
  exact div_self (mul_ne_zero (norm_ne_zero_iff.2 h1) (norm_ne_zero_iff.2 h2))

theorem farEnd_root {z : ℂ} (hz : ‖z‖ < 1) : rootMap z (farEnd z) = 1 := by
  have hs : ‖star z‖ < 1 := by simpa using hz
  have h2 : 1 - star z ≠ 0 := by
    have := P607.plus_ne (z := -star z) (by simpa using hz)
    rwa [← sub_eq_add_neg] at this
  refine farEnd_spec (P607.plus_ne hz) h2 (P607.plus_ne hs) fun h => ?_
  have h3 : ‖star z * z‖ = 1 := by rw [← sub_eq_zero.1 h]; simp
  rw [norm_mul, norm_star] at h3
  nlinarith [norm_nonneg z]

theorem label_far {d : DiskState × ℂ} {l : ℝ} (H : P601.CriticalReady d.1) (hC : CircleLength d.1.2.2 l)
    (hz : ‖d.2‖ < 1) :
    lengthTurn (circleLen 2 (discOf 2 d)) 1 (farEnd d.2) = lengthTurn d.1.2.2 (-1) 1 := by
  have he := (P601.critical_chart_state H hz).1
  have hg : rootMap d.2 = autMap (P607.fromPoint d.2 hz) := (funext (P607.fromPoint_map hz)).symm
  have h1 : (1 : ℂ) ≠ farEnd d.2 := fun h => by
    have h2 := farEnd_root hz
    rw [← h, rootMap_one hz] at h2
    norm_num at h2
  rw [hg] at he
  have hc := P601.circle_pull (P607.fromPoint d.2 hz) (P625.length_supported _) he hC
  have hm := P104.arc_mass (P607.fromPoint d.2 hz) hc.1 (x := 1) (y := farEnd d.2) (by simp) (farEnd_norm hz) h1
  rw [he, ← hg, rootMap_one hz, farEnd_root hz] at hm
  unfold lengthTurn
  rw [hm, hc.2.1, hC.2.1]

/-! ### A measurable version of the code -/

def frac (d : DiskState) : ℝ := lengthTurn d.2.2 (-1) 1

theorem measurable_frac : Measurable frac := by
  have h : Measurable fun d : DiskState => (d.2.2 : Measure ℂ) := measurable_subtype_coe.comp measurable_snd.snd
  exact (((Measure.measurable_coe (P91.measurableSet_arc _ _)).comp h).div
    ((Measure.measurable_coe MeasurableSet.univ).comp h)).ennreal_toReal

def code (d : DiskState × ℂ) : ℝ × PField := (frac d.1, P607.centered 2 (S05.unitField 2 d.1) d.2 (-1))

theorem measurable_code : Measurable code :=
  (measurable_frac.comp measurable_fst).prodMk ((P607.measurable_centered 2).comp
    (((P104.measurable_unitField 2).comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)))

theorem code_ae {l : ℝ} (hl : 0 < l) : code =ᵐ[markedDisk 2 l] P621.diskCode := by
  filter_upwards [P601.marked_lift (P601.critical_ready hl), P607.markedDisk_inside hl,
    P601.marked_lift ((P430.disk_limit l hl).2.1.mono fun d hd => hd.1)] with d h1 h2 h3
  exact Prod.ext (label_far h1 h3 h2).symm (P607.centered_discOf 2 d h2)

/-! ### The integral -/

attribute [local irreducible] P607.halfTest P607.halfAM P607.rootedTest
attribute [local irreducible] S04.diskField S04.diskState S04.diskHalfLaw S04.diskLaw S04.shapeLaw

theorem code_rooted {l : ℝ} (hl : 0 < l) {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, F ((code d).2, l * (code d).1) ∂markedDisk 2 l =
      ∫⁻ d, P607.rootedTest F (l * frac d) (d, -1) ∂diskLaw 2 l := by
  have mF : Measurable fun d => F ((code d).2, l * (code d).1) :=
    hF.comp (measurable_code.snd.prodMk (measurable_code.fst.const_mul l))
  rw [markedDisk, Measure.lintegral_bind (P607.measurable_finite_graph (m := fun d : DiskState => d.2.1)
    measurable_snd.fst).aemeasurable mF.aemeasurable]
  refine lintegral_congr_ae ((P607.disk_area_inside hl).mono fun d hd => ?_)
  dsimp only
  rw [lintegral_map mF measurable_prodMk_left]
  unfold P607.rootedTest
  simp only [norm_neg, norm_one, ite_true]
  rw [Measure.restrict_eq_self_of_ae_mem (by simpa only [mem_ball_zero_iff] using hd)]
  rfl

theorem rooted_half {l : ℝ} (hl : 0 < l) {F : PField × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ d, P607.rootedTest F (l * frac d) (d, -1) ∂diskLaw 2 l =
      ∫⁻ h, P607.halfTest F (S41.sideLens 2 h).2 h ∂diskHalfLaw 2 l := by
  have m1 : Measurable fun h : HField => P607.halfTest F (S41.sideLens 2 h).2 h :=
    (P607.measurable_halfTest hF).comp (measurable_id.prodMk (P281.measurable_sideLens 2).snd)
  have m2 : Measurable fun d : DiskState => P607.rootedTest F (l * frac d) (d, -1) :=
    (P607.measurable_rootedTest hF).comp
      ((measurable_id.prodMk measurable_const).prodMk (measurable_frac.const_mul l))
  have mhalf : Measurable (fun ω => chg 2 hWin Complex.log (S04.diskField 2 l ω)) := P88.measurable_halfSample 2 l
  have mdisk : Measurable (fun ω => diskState 2 (S04.diskField 2 l ω)) :=
    (P101.measurable_state 2).comp (measurable_const.prodMk measurable_id)
  have hC : ∀ᵐ d ∂diskLaw 2 l, CircleLength d.2.2 l := (P430.disk_limit l hl).2.1.mono fun d hd => hd.1
  have hS : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  rw [diskLaw] at hC
  have hC' := ae_of_ae_map mdisk.aemeasurable hC
  rw [diskHalfLaw, diskLaw, lintegral_map m1 mhalf, lintegral_map m2 mdisk]
  rw [hS] at hC' ⊢
  apply lintegral_congr_ae
  filter_upwards [P468.critical_disk_good_area l, hC'] with ω hω hc
  have hs : (S41.sideLens 2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω))).2 = l * frac (diskState 2 (S04.diskField 2 l ω)) :=
    congrArg Prod.snd (P281.sideLens_eq le_rfl hl hc)
  change _ = P607.halfTest F (S41.sideLens 2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω))).2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω))
  rw [hs, ← P607.rootedTest_half hF _ hω]
  change _ = P607.rootedTest F _ (diskState 2 (MoT.Anc6.toStrip 2 (MoT.Anc6.ofStrip 2 (S04.diskField 2 l ω))), -1)
  rw [S06P9.toStrip_ofStrip]

theorem code_law {l : ℝ} (hl : 0 < l) : (markedDisk 2 l).map code = S08.phaseLaw.prod (discLaw 2 l) := by
  have := (P601.disc_basic hl).1
  refine Measure.ext_of_lintegral _ fun G hG => ?_
  have hF : Measurable fun p : PField × ℝ => G (p.2 / l, p.1) :=
    hG.comp ((measurable_snd.div_const l).prodMk measurable_fst)
  have e := (code_rooted hl hF).trans ((rooted_half hl hF).trans (P607.halfTest_disk_split hl hF))
  simp only [mul_div_cancel_left₀ _ hl.ne'] at e
  rw [lintegral_map hG measurable_code, lintegral_prod _ hG.aemeasurable, S08.phaseLaw,
    ← restrict_Ioo_eq_restrict_Ico]
  exact e

theorem Gap2_of : CriticalFK.P621.Gap2 := fun _ hl =>
  ⟨measurable_code.aemeasurable.congr (code_ae hl), (Measure.map_congr (code_ae hl)).symm.trans (code_law hl)⟩

#print axioms Gap2_of
end CriticalFK.P759
