import CriticalFK.P63Dilations
import CriticalFK.P63Constants
import MoT.Pf.S24_N11
import MoT.S04C3B

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63
open MoT MoT.Anc MoT.Pf.S24_N7

theorem exists_area (γ : ℝ) :
    ∃ κ : Kernel PlaneField ℂ, IsSFiniteKernel κ ∧ ∀ h, κ h = planeArea γ h := by
  let κ : Kernel (Fld deletedPlane) ℂ :=
    ⟨qArea γ, ((MoT.S03A2M.choice_borel γ).1 deletedPlane).1⟩
  haveI : IsSFiniteKernel κ := MoT.Pf.S24_N11.sfinite_area γ _
  exact ⟨κ.comap _ MoT.S03A6B.meas_rest, inferInstance, fun _ => rfl⟩

def band : Set ℂ := {x | ‖x‖ ∈ Ico 1 (Real.exp 1)}

theorem measurableSet_band : MeasurableSet band := measurableSet_Ico.preimage measurable_norm

theorem band_ne_zero {x : ℂ} (hx : x ∈ band) : x ≠ 0 := by
  intro h
  have := hx.1
  rw [h, norm_zero] at this
  norm_num at this

def mark (F : PlaneField × ℂ → ℝ≥0∞) (p : PlaneField × ℂ) : ℝ≥0∞ :=
  band.indicator (fun x => F (p.1, x)) p.2

theorem measurable_mark {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) :
    Measurable (mark F) := hF.indicator (measurableSet_band.preimage measurable_snd)

def J (γ : ℝ) (F : PlaneField × ℂ → ℝ≥0∞) (h : PlaneField) : ℝ≥0∞ :=
  ∫⁻ x, mark F (h, x) ∂planeArea γ h

theorem measurable_J {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (γ : ℝ) :
    Measurable (J γ F) := by
  obtain ⟨κ, hk, he⟩ := exists_area γ
  have h := (measurable_mark hF).lintegral_kernel_prod_right' (κ := κ)
  unfold J
  convert h using 1
  funext h
  rw [he]

theorem planeArea_mul {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField}
    (H : Sk03.AreaGood γ (restrictField deletedPlane h)) {c : ℂ} (hc : c ≠ 0) :
    planeArea γ (chg γ ⊤ (mulChart c) h) = (planeArea γ h).map (fun x => x / c) := by
  have hf := MoT.S05M4.conf_del hc
  have hi := MoT.S05M4.conf_del (inv_ne_zero hc)
  obtain ⟨H1, H2⟩ := MoT.S03A4.area_chart hγ H hf
  unfold planeArea
  rw [MoT.S03S2.rest_chg γ (conf_mul_plane hc) le_top,
    ← MoT.S03S2.chg_rest γ hf le_top]
  ext B hB
  rw [Measure.map_apply (f := fun x : ℂ => x / c) (measurable_id.div_const c) hB,
    MoT.S05M4.qArea_dom H1, H2 _ inter_subset_right (hB.inter deletedPlane.isOpen.measurableSet),
    MoT.S05M4.qArea_dom H ((fun x : ℂ => x / c) ⁻¹' B)]
  apply congrArg (qArea γ (restrictField deletedPlane h))
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hyD⟩, rfl⟩
    exact ⟨by simpa only [mem_preimage, mulChart, mul_div_cancel_left₀ y hc] using hy, hf.maps hyD⟩
  · rintro ⟨hx, hxD⟩
    refine ⟨x / c, ⟨hx, ?_⟩, ?_⟩
    · simpa only [mulChart, div_eq_mul_inv, mul_comm] using hi.maps hxD
    · exact mul_div_cancel₀ x hc

theorem ae_good_sphere {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (W : ℝ) :
    ∀ᵐ h ∂sphereField γ W, Sk03.AreaGood γ (restrictField deletedPlane h) := by
  have h := (MoT.S03S2.marked_sphere γ W).1
  rw [MoT.S03A6B.off_eq] at h
  exact ae_of_ae_map MoT.S03A6B.meas_rest.aemeasurable (MoT.S05M4.ae_area hγ h)

/-- Each nonzero mark belongs to the unit-width annulus for a set of shifts of length one. -/
theorem all_shifts {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F)
    {h : PlaneField} (H : Sk03.AreaGood γ (restrictField deletedPlane h)) :
    ∫⁻ s : ℝ, J γ F (seen γ s h) = ∫⁻ x, F (h, x) ∂planeArea γ h := by
  obtain ⟨κ, hk, he⟩ := exists_area γ
  haveI : SFinite (planeArea γ h) := by rw [← he h]; infer_instance
  have e1 (s : ℝ) : J γ F (seen γ s h) =
      ∫⁻ x, mark F (seen γ s h, x / (Real.exp s : ℝ)) ∂planeArea γ h := by
    unfold J seen
    rw [planeArea_mul hγ H (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne')]
    exact lintegral_map ((measurable_mark hF).comp measurable_prodMk_left)
      (measurable_id.div_const _)
  have m : Measurable fun p : ℝ × ℂ => mark F (seen γ p.1 h, p.2 / (Real.exp p.1 : ℝ)) := by
    refine (measurable_mark hF).comp
      (((measurable_seen γ).comp (measurable_const.prodMk measurable_fst)).prodMk ?_)
    exact measurable_snd.div (Complex.measurable_ofReal.comp measurable_fst.exp)
  simp only [e1]
  rw [lintegral_lintegral_swap m.aemeasurable]
  refine lintegral_congr_ae ?_
  have hz : ∀ᵐ x ∂planeArea γ h, x ≠ 0 := by
    have h0 := H.lim.1
    rw [MoT.S03A6B.points_del, compl_compl] at h0
    exact (ae_iff).2 (by simpa only [not_not, setOf_eq_eq_singleton, planeArea] using h0)
  filter_upwards [hz] with x hx
  have e2 (s : ℝ) : mark F (seen γ s h, x / (Real.exp s : ℝ)) =
      (Ioc (Real.log ‖x‖ - 1) (Real.log ‖x‖)).indicator (fun _ => F (h, x)) s := by
    have hp : 0 < ‖x‖ / Real.exp s := div_pos (norm_pos_iff.2 hx) (Real.exp_pos s)
    have hl : Real.log (‖x‖ / Real.exp s) = Real.log ‖x‖ - s := by
      rw [Real.log_div (norm_ne_zero_iff.2 hx) (Real.exp_pos s).ne', Real.log_exp]
    have hb : x / (Real.exp s : ℝ) ∈ band ↔ s ∈ Ioc (Real.log ‖x‖ - 1) (Real.log ‖x‖) := by
      change ‖x / (Real.exp s : ℝ)‖ ∈ Ico _ _ ↔ _
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le,
        mem_Ico, mem_Ioc, ← Real.log_nonneg_iff hp, ← Real.log_lt_iff_lt_exp hp, hl]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    unfold mark
    by_cases hs : s ∈ Ioc (Real.log ‖x‖ - 1) (Real.log ‖x‖)
    · rw [indicator_of_mem hs, indicator_of_mem (hb.2 hs)]
      exact hC h x _ (Complex.ofReal_ne_zero.2 (Real.exp_pos s).ne')
    · rw [indicator_of_notMem hs, indicator_of_notMem (fun h => hs (hb.1 h))]
  simp only [e2]
  rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc]
  simp

theorem left_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2)
    {F : PlaneField × ℂ → ℝ≥0∞} (hF : Measurable F) (hC : S33.ChartFree γ F) :
    ∫⁻ h, ∫⁻ x, F (h, x) ∂planeArea γ h ∂sphereField γ (4 - γ ^ 2) =
      ∫⁻ X, ∫⁻ Y, J γ F (fl γ (scalePath X, Y)) ∂Lt
        ∂liftLaw (√2 * coneDrift γ (4 - γ ^ 2)) := by
  rw [← sphere_shift γ (sphere_drift_pos hγ) (measurable_J hF γ)]
  change _ = ∫⁻ h, (∫⁻ s : ℝ, J γ F (seen γ s h)) ∂sphereField γ (4 - γ ^ 2)
  exact lintegral_congr_ae ((ae_good_sphere hγ _).mono fun h H => (all_shifts hγ hF hC H).symm)

end CriticalFK.P63
