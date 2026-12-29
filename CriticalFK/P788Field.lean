import CriticalFK.P605Tails
import CriticalFK.P605Meas
import CriticalFK.P616Centre
import MoT.S05M6

/-! P788, fields and paths: the inward zoom preserves `latCore`, is jointly measurable, and painting the radial part gives the sphere observation. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P788
open S49 P605 MoT.S03S2

/-! ### Paths -/

theorem deficit_cont {w : Rad} (h1 : ∀ i, w.1 i 0 = 0) (h2 : ∀ i, w.2 i 0 = 0) : Continuous (deficit w) := by
  have c : ∀ b : S01.VectorPath, Continuous (condPos 1 0 b) := fun b => continuous_condPos 1 0 b
  refine Continuous.if_le ((c _).comp continuous_real_toNNReal) ((c _).comp (continuous_real_toNNReal.comp continuous_neg))
    continuous_const continuous_id fun t ht => ?_
  obtain rfl : t = 0 := ht.symm
  simp [condPos, h1, h2]

theorem ae_start : ∀ᵐ w ∂S01.vectorWiener, ∀ i, w i 0 = 0 := by
  refine ae_all_iff.2 fun i => ?_
  have h : ∀ᵐ b ∂wiener, b 0 = 0 := by
    rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero
  exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae h

theorem ae_cont : ∀ᵐ w ∂radLaw, Continuous (deficit w) := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_start,
    Measure.quasiMeasurePreserving_snd.ae ae_start] with w h1 h2
  exact deficit_cont h1 h2

/-! ### The zoom -/

theorem conf_zoom {K s : ℝ} (hs : 0 ≤ s) : Conf (P616.dil s) (coreWin K) (coreWin K) := by
  refine ⟨(P616.dil_diff s).differentiableOn, (P616.dil_inj s).injOn, fun z hz => ?_⟩
  obtain ⟨h0, h1⟩ := P616.mem_core.1 hz
  refine P616.mem_core.2 ⟨mul_ne_zero (P616.dil_ne s) h0, ?_⟩
  rw [P616.norm_dil]
  exact (mul_le_of_le_one_left (norm_nonneg z) (Real.exp_le_one_iff.2 (by linarith))).trans_lt h1

theorem corr_zero (f : ℂ → ℂ) : corr 0 f = fun _ => 0 := by
  funext z
  simp [corr, Q, QuantumZipper.Qc]

theorem zoom_rest {K s : ℝ} (hs : 0 ≤ s) (Y : PlaneField) :
    zoom K s (restrictField (coreWin K) Y) = restrictField (coreWin K) (P616.dilY s Y) := by
  show chg 0 (coreWin K) (P616.dil s) (restrictField (coreWin K) Y) = _
  rw [chg_rest 0 (conf_zoom hs) le_top]
  unfold chg
  rw [corr_zero]
  exact (Lib.N21_2.restrictField_pullAdd (le_top : coreWin K ≤ ⊤) (P616.conf_top s).diff (P616.conf_top s).inj
    (P616.conf_top s).maps continuousOn_const Y).symm

theorem meas_rest (K : ℝ) : Measurable (restrictField (coreWin K) : PlaneField → Fld (coreWin K)) :=
  Lib.N2_3R.measurable_restrictField le_top

instance (K : ℝ) : IsProbabilityMeasure (latCore K) :=
  (Measure.isProbabilityMeasure_map_iff (meas_rest K).aemeasurable).2 inferInstance

/-- The zoom at nonnegative times is jointly measurable. -/
theorem measurable_zoom (K : ℝ) :
    Measurable fun q : Fld (coreWin K) × ℝ => zoom K (max q.2 0) q.1 :=
  S05M6.measurable_chg_family (Ω := ℝ) 0 (F := fun s z => P616.dil (max s 0) z)
    (fun s => conf_zoom (le_max_right s 0)) fun z _ => by
      unfold P616.dil
      fun_prop

/-- Dilation invariance on the core. -/
theorem lintegral_zoom {K s : ℝ} (hs : 0 ≤ s) {f : Fld (coreWin K) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G, f (zoom K s G) ∂latCore K = ∫⁻ G, f G ∂latCore K := by
  have hz : Measurable (zoom K s) := measurable_chg 0 (conf_zoom hs)
  unfold latCore
  rw [lintegral_map (f := fun G => f (zoom K s G)) (hf.comp hz) (meas_rest K), lintegral_map hf (meas_rest K)]
  simp only [zoom_rest hs]
  exact (P616.dilY_law s).lintegral_comp (hf.comp (meas_rest K))

/-! ### The radial part -/

theorem measurable_paint (K : ℝ) (w : Rad) (h : ℝ) : Measurable (paint K w h) :=
  measurable_const.prodMk (S03S2.meas_add measurable_id measurable_const)

theorem paint_rest {K : ℝ} {w : Rad} (hw : Continuous (deficit w)) (h : ℝ) (Y : PlaneField) :
    paint K w h (restrictField (coreWin K) Y) = centredSphere K (h, (w.1, w.2, Y)) := by
  unfold paint centredSphere
  rw [P616.twoEnded_eq hw, rest_add (P616.core_le K), rest_rest (P616.core_le K) le_top,
    rest_reg (P616.core_le K) (loc_cont (P616.radSph_cont hw h))]
  rfl

/-- Mean over the lateral field, radial paths and height fixed. -/
def avg (K : ℝ) (F : ℝ × Fld (coreWin K) → ℝ≥0∞) (a : Rad × ℝ) : ℝ≥0∞ :=
  ∫⁻ G, F (paint K a.1 a.2 G) ∂latCore K

end CriticalFK.P788
