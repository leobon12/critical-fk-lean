import CriticalFK.P605Plan
import CriticalFK.P616Centre

/-! P787 (Gap3 of P605), the deterministic part: the disk in the chart centred at the circle of its maximum is painted on the
zoom of the field, and the zoom may be done in two steps. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P787
open S49 P605 MoT.S03F1 MoT.S03S2
open P616 (dil mem_core mem_del dil_ne norm_dil log_dil dil_diff dil_inj corr_dil radSph)

theorem corr_zero (f : ℂ → ℂ) : corr 0 f = fun _ => 0 := by
  funext z; simp [corr, Q, QuantumZipper.Qc]

/-- Charge 2 against charge 0. -/
theorem chg_two {U V : Window} {f : ℂ → ℂ} (hf : Conf f V U) (G : Fld U) :
    chg 2 V f G = chg 0 V f G + regular V (corr 2 f) := by
  rw [chg_eq 2 hf]
  congr 1
  unfold chg S03F1.comp
  rw [corr_zero]

theorem conf_zoom (K : ℝ) {s : ℝ} (hs : 0 ≤ s) : Conf (dil s) (coreWin K) (coreWin K) := by
  refine ⟨(dil_diff s).differentiableOn, (dil_inj s).injOn, fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := mem_core.1 hz
  refine mem_core.2 ⟨mul_ne_zero (dil_ne s) h0, ?_⟩
  rw [norm_dil]
  exact (mul_le_of_le_one_left (norm_nonneg z) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))).trans_lt h1

/-- The zoom in two steps. -/
theorem zoom_inner {K R T : ℝ} (hKR : K ≤ R) (hRT : R ≤ T) (G : PField) :
    zoom K (T - R) (inner K R G) = chg 0 (coreWin K) (dil T) G := by
  have h := MoT.chg_comp 0 (P616.conf_core hKR) (conf_zoom K (sub_nonneg.2 hRT)) G
  refine h.trans ?_
  congr 1
  funext z
  show (Real.exp (-R) : ℂ) * ((Real.exp (-(T - R)) : ℂ) * z) = (Real.exp (-T) : ℂ) * z
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  congr 3; ring

/-- **The centred disk is painted on the zoomed field.** -/
theorem centred {w : Rad} (hw : Continuous (deficit w)) (l M : ℝ) (G : PField) {K : ℝ} (hK : K ≤ lastTime w M) :
    chg 2 (coreWin K) (dil (lastTime w M)) (polarDisk l (w, G, M)) =
      (paint K w (edgeValue l G + M) (chg 0 (coreWin K) (dil (lastTime w M)) G)).2 := by
  set T := lastTime w M
  set H := edgeValue l G + M
  have hf := P616.conf_core hK
  have sp : points pWin ⊆ points deletedPlane := fun u hu => mem_del.2 (P603.p_ne hu)
  have cl : ContinuousOn (fun u : ℂ => Real.log ‖u‖) (points pWin) := P52.continuousOn_lognorm.mono sp
  let F : ℂ → ℝ := fun u => H - deficit w (Real.log ‖u‖ + T) - 2 * Real.log ‖u‖
  have cF : ContinuousOn F (points pWin) :=
    (continuousOn_const.sub (hw.comp_continuousOn (cl.add continuousOn_const))).sub (continuousOn_const.mul cl)
  have cF' : ContinuousOn (fun z => F (dil T z)) (points (coreWin K)) :=
    cF.comp (dil_diff T).continuous.continuousOn hf.maps
  show chg 2 (coreWin K) (dil T) (G + regular pWin F) = _
  rw [chg_add 2 hf G cF, chg_two hf, add_assoc, ← reg_add (loc_cont (hf.corr_cont 2)) (loc_cont cF')]
  show _ = chg 0 (coreWin K) (dil T) G + regular (coreWin K) (fun z => H - deficit w (Real.log ‖z‖) - 2 * Real.log ‖z‖)
  congr 1
  refine reg_congr fun z hz => ?_
  show corr 2 (dil T) z + (H - deficit w (Real.log ‖dil T z‖ + T) - 2 * Real.log ‖dil T z‖) = _
  rw [corr_dil, log_dil T (mem_core.1 hz).1, sub_add_cancel]; ring

/-! ## Continuity of the deficit -/

theorem ae_start : ∀ᵐ w ∂S01.vectorWiener, ∀ i, w i 0 = 0 := by
  refine ae_all_iff.2 fun i => ?_
  have h : ∀ᵐ b ∂wiener, b 0 = 0 := by
    rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero
  exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae h

theorem ae_cont : ∀ᵐ w ∂radLaw, Continuous (deficit w) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_start, Measure.quasiMeasurePreserving_snd.ae ae_start]
    with w h1 h2
  have c : ∀ b : S01.VectorPath, Continuous (condPos 1 0 b) := fun b => MoT.continuous_condPos 1 0 b
  refine Continuous.if_le ((c _).comp continuous_real_toNNReal)
    ((c _).comp (continuous_real_toNNReal.comp continuous_neg)) continuous_const continuous_id fun t ht => ?_
  obtain rfl : t = 0 := ht.symm
  simp [condPos, h1, h2]

/-! ## Measurable painting -/

/-- The radial part, as a measurable function of the paths and the height. -/
def radF (K : ℝ) (a : Rad × ℝ) : Fld (coreWin K) :=
  restrictField (coreWin K) (twoEndedAt (a.2, (a.1.1, a.1.2, 0)))

theorem measurable_radF (K : ℝ) : Measurable (radF K) :=
  ((Lib.N2_3R.measurable_restrictField (P605.core_le K)).comp measurable_twoEndedAt).comp
    (measurable_snd.prodMk (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_const)))

theorem radF_eq (K : ℝ) {w : Rad} (hw : Continuous (deficit w)) (h : ℝ) :
    radF K (w, h) = regular (coreWin K) (fun z => h - deficit w (Real.log ‖z‖) - 2 * Real.log ‖z‖) := by
  have h0 : restrictField deletedPlane (0 : PlaneField) = 0 := by
    refine fext fun φ => ?_
    rw [S03F1.restrict_eval le_top]; rfl
  unfold radF
  rw [P616.twoEnded_eq hw, h0, zero_add, rest_reg (P605.core_le K) (loc_cont (P616.radSph_cont hw h))]
  rfl

theorem measurable_addF {W : Window} : Measurable fun p : Fld W × Fld W => p.1 + p.2 :=
  Lib.N2_3R.measurable_fld_iff.2 fun φ =>
    ((measurable_eval φ).comp measurable_fst).add ((measurable_eval φ).comp measurable_snd)

end CriticalFK.P787
