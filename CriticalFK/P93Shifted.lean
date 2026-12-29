import CriticalFK.P93Tilt
import LQGMetric.Papers.GM.S1.Dilate

/-! Negative moments of the rescaled mass under the tilted laws, uniformly in
the scale, the centre and the tilt. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open MoT.S03A9A
open LQGMetric (circleAvg affineComp addConst ofCont addFun)
open LQGMetric.CircleAvg
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93

variable {ρ : ℝ}

theorem ofCont_eq (f : C(ℂ, ℝ)) : (ofCont f : PlaneField) = regular ⊤ f :=
  S03F2.eq_regular fun φ => by
    rw [LQGMetric.ofCont_apply]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)

/-- A shift of the field shifts the normalized rescaled field. -/
theorem zoom_add (hρ : 0 < ρ) (x : ℝ) (f : C(ℂ, ℝ)) : ∀ᵐ h ∂W,
    zoom ρ x (h + regular ⊤ f) = zoom ρ x h +
      regular ⊤ fun w => f (ρ * w + x) - Real.circleAverage f x ρ := by
  filter_upwards [ae_tendsto_mollAvg P40.wholePlaneLaw_normalized.1 (x : ℂ) hρ] with h ⟨m, hm⟩
  have h1 : circleAvg (h + regular ⊤ f) ρ x = circleAvg h ρ x + Real.circleAverage f x ρ := by
    have e : (h + regular ⊤ f - ofCont f : PlaneField) = h := by
      rw [← ofCont_eq]; exact add_sub_cancel_right _ _
    have hm' : Tendsto (fun n => mollAvg (h + regular ⊤ f - ofCont f) n x ρ) atTop (𝓝 m) := by
      rw [e]; exact hm
    rw [(circleAvg_eq_sub_ofCont_add hm').2, e]
  have h2 : affineComp ρ x (h + regular ⊤ f) =
      affineComp ρ x h + regular ⊤ fun w => f (ρ * w + x) := by
    rw [← ofCont_eq, LQGMetric.GM.affineComp_add, LQGMetric.GM.affineComp_ofCont hρ, ofCont_eq]
    rfl
  have hc : Continuous fun w : ℂ => f (ρ * w + x) := by fun_prop
  unfold zoom
  rw [h1, h2, ← S03F1.shift_eq_addConst, ← S03F1.shift_eq_addConst]
  unfold IGBlueprint.shift
  have h3 : regular (⊤ : Window) (fun w : ℂ => f (ρ * w + x) + -(circleAvg h ρ x + Real.circleAverage f x ρ)) =
      regular ⊤ (fun w : ℂ => f (ρ * w + x)) + regular ⊤ fun _ => -(circleAvg h ρ x + Real.circleAverage f x ρ) :=
    S03S2.reg_add (S03S2.loc_cont hc.continuousOn) (S03S2.loc_cont continuousOn_const)
  have h4 : regular (⊤ : Window) (fun w : ℂ => -circleAvg h ρ x + (f (ρ * w + x) - Real.circleAverage f x ρ)) =
      regular ⊤ (fun _ : ℂ => -circleAvg h ρ x) + regular ⊤ fun w => f (ρ * w + x) - Real.circleAverage f x ρ :=
    S03S2.reg_add (S03S2.loc_cont continuousOn_const)
      (S03S2.loc_cont (hc.sub continuous_const).continuousOn)
  rw [add_assoc, add_assoc, ← h3, ← h4]
  congr 2; funext w; ring

theorem near_average {f : ℂ → ℝ} (hf : Continuous f) (hρ : 0 < ρ) {x p : ℂ} {B : ℝ}
    (h : ∀ y ∈ Metric.sphere x ρ, |f p - f y| ≤ B) : |f p - Real.circleAverage f x ρ| ≤ B := by
  have hi : ∀ g : ℂ → ℝ, Continuous g → CircleIntegrable g x ρ :=
    fun g hg => hg.continuousOn.circleIntegrable hρ.le
  have e : f p - Real.circleAverage f x ρ = Real.circleAverage (fun y => f p - f y) x ρ := by
    rw [Real.circleAverage_fun_sub (hi _ continuous_const) (hi _ hf), Real.circleAverage_const]
  rw [e]
  refine Real.abs_circleAverage_le_circleAverage_abs.trans ?_
  refine Real.circleAverage_mono_on_of_le_circle (hi _ (continuous_const.sub hf).abs) fun y hy => ?_
  exact h y (by rwa [abs_of_pos hρ] at hy)

theorem dir_osc {D x t : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hx : |x| ≤ 1 / 2) (hD : 0 ≤ D) (ht : |t| ≤ D)
    {y : ℂ} (hy : y ∈ Metric.sphere (x : ℂ) ρ) :
    |dir x ρ (ρ * t + x) - dir x ρ y| ≤ 4 * Real.log (5 + D) := by
  have hl : 0 ≤ Real.log (5 + D) := Real.log_nonneg (by linarith)
  have a1 : ∀ z : ℂ, ‖z‖ ≤ 5 + D → 0 ≤ circLog 0 4 z ∧ circLog 0 4 z ≤ Real.log (5 + D) := fun z hz => by
    rw [circLog_eq_log_max (by norm_num), zero_sub, norm_neg]
    exact ⟨Real.log_nonneg (le_max_of_le_left (by norm_num)),
      Real.log_le_log (by positivity) (max_le (by linarith) hz)⟩
  have hxn : ‖(x : ℂ)‖ ≤ 1 / 2 := by rwa [Complex.norm_real]
  have htn : ‖(ρ : ℂ) * t‖ = ρ * |t| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hρ.le, Real.norm_eq_abs]
  have hρt : ρ * |t| ≤ D := by nlinarith [abs_nonneg t]
  have hy' : ‖y - x‖ = ρ := mem_sphere_iff_norm.1 hy
  have b1 := a1 (ρ * t + x) ((norm_add_le _ _).trans (by rw [htn]; linarith))
  have b2 := a1 y (by
    have := norm_add_le (y - x) (x : ℂ)
    rw [sub_add_cancel, hy'] at this; linarith)
  have c1 : circLog x ρ (ρ * t + x) = Real.log ρ + Real.log (max 1 |t|) := by
    rw [circLog_eq_log_max hρ, ← Real.log_mul hρ.ne' (by positivity), norm_sub_rev, add_sub_cancel_right,
      htn, mul_max_of_nonneg _ _ hρ.le, mul_one]
  have c2 : circLog x ρ y = Real.log ρ := by
    rw [circLog_eq_log_max hρ, norm_sub_rev, hy', max_self]
  have c3 : 0 ≤ Real.log (max 1 |t|) := Real.log_nonneg (le_max_left _ _)
  have c4 : Real.log (max 1 |t|) ≤ Real.log (5 + D) :=
    Real.log_le_log (by positivity) (max_le (by linarith) (by linarith))
  have e : dir x ρ (ρ * t + x) - dir x ρ y =
      √2 * (circLog 0 4 (ρ * t + x) - circLog 0 4 y - Real.log (max 1 |t|)) := by
    unfold dir; rw [c1, c2]; ring
  have h2 : √2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [e, abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h3 : |circLog 0 4 (ρ * t + x) - circLog 0 4 y - Real.log (max 1 |t|)| ≤ 2 * Real.log (5 + D) :=
    abs_le.2 ⟨by linarith [b1.1, b2.2], by linarith [b1.2, b2.1]⟩
  nlinarith [abs_nonneg (circLog 0 4 (ρ * t + x) - circLog 0 4 y - Real.log (max 1 |t|)),
    Real.sqrt_nonneg 2]

/-- The tilted whole-plane law. -/
def tiltW (x ρ lam : ℝ) : Measure PlaneField :=
  S03F4.tilt W (fun h => lam * obs x ρ h) (∫ h, (lam * obs x ρ h) ^ 2 ∂W)

theorem tiltW_ac (x ρ lam : ℝ) : tiltW x ρ lam ≪ W := S03F4.tilt_ac _ _

theorem tiltW_prob (x : ℝ) (hρ : 0 < ρ) (lam : ℝ) : IsProbabilityMeasure (tiltW x ρ lam) := by
  obtain ⟨c, hc⟩ := tilt_law x hρ lam
  rw [tiltW, hc]
  infer_instance

/-- **Negative moments of the rescaled mass under all tilts.** -/
theorem zoom_neg (hC : S04.U4_2_local_chaos) {d D Λ q : ℝ} (hd : 0 < d) (hD : 0 ≤ D) (hq : 0 < q) :
    ∃ γ₀ ∈ Ico (0 : ℝ) 2, ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ γ ∈ Ioo γ₀ 2, ∀ ρ x lam a b : ℝ, 0 < ρ → ρ ≤ 1 →
      |x| ≤ 1 / 2 → |lam| ≤ Λ → 0 < a → b ≤ D → d ≤ b - a →
      ∫⁻ h, line γ (zoom ρ x h) (Ioo a b) ^ (-q) ∂tiltW x ρ lam ≤ C := by
  obtain ⟨γ₀, hγ₀, C, hCt, hb⟩ := line_unif hC (D := D) hd (q := 2 * q) (by linarith)
  let M : ℝ := 2 * (Λ * (4 * Real.log (5 + D)))
  refine ⟨γ₀, hγ₀, ENNReal.ofReal (Real.exp (2 * q * M)) + C, ENNReal.add_lt_top.2
    ⟨ENNReal.ofReal_lt_top, hCt⟩, fun γ hγ ρ x lam a b hρ hρ1 hx hlam ha hbD hab => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨hγ₀.1.trans_lt hγ.1, hγ.2⟩
  obtain ⟨c, hc⟩ := tilt_law x hρ lam
  let f : C(ℂ, ℝ) := ⟨fun w => lam * (dir x ρ w - c), by have := continuous_dir x hρ; fun_prop⟩
  have hm : Measurable fun h => line γ (zoom ρ x h) (Ioo a b) ^ (-q) :=
    ((measurable_line γ measurableSet_Ioo).comp (measurable_zoom ρ x)).pow_const _
  have hm2 : Measurable fun h => line γ (zoom ρ x h) (Ioo a b) ^ (-(2 * q)) :=
    ((measurable_line γ measurableSet_Ioo).comp (measurable_zoom ρ x)).pow_const _
  have hgood : ∀ᵐ h ∂W, EdgeGood γ univ (refl (zoom ρ x h)) :=
    ae_of_ae_map (measurable_zoom ρ x).aemeasurable (by rw [zoom_law hρ]; exact refl_good hγ')
  rw [tiltW, hc, lintegral_map hm (Lib.N25_2.measurable_add_fld _)]
  have h5 : ∫⁻ h, line γ (zoom ρ x h) (Ioo a b) ^ (-(2 * q)) ∂W ≤ C := by
    refine le_trans (le_of_eq ?_) (hb γ hγ a b ha (by linarith) hab)
    conv_rhs => rw [← zoom_law hρ x]
    rw [lintegral_map ((measurable_line γ measurableSet_Ioo).pow_const _) (measurable_zoom ρ x)]
  refine le_trans (lintegral_mono_ae (g := fun h => ENNReal.ofReal (Real.exp (2 * q * M)) +
    line γ (zoom ρ x h) (Ioo a b) ^ (-(2 * q))) ?_) ?_
  · filter_upwards [zoom_add hρ x f, hgood] with h h1 h2
    refine neg_rpow_le hq ?_
    have hwc : Continuous fun w : ℂ => f (ρ * w + x) - Real.circleAverage f x ρ := by fun_prop
    change _ ≤ line γ (zoom ρ x (h + regular ⊤ f)) _
    rw [h1]
    unfold line refl
    rw [S03S2.even_add P95.star_top le_top, S03S2.even_reg P95.star_top le_top hwc.continuousOn]
    refine (weyl_bounds hγ' flat_line h2 (S03S2.evenFn_cont (A := univ) (fun _ _ => mem_univ _)
      hwc.continuousOn |>.mono (subset_univ _)) measurableSet_Ioo fun t ht => ?_).1
    refine (even_le _ t).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    refine near_average f.continuous hρ fun y hy => ?_
    have h3 := dir_osc (t := t) hρ hρ1 hx hD (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) hy
    change |lam * (dir x ρ _ - c) - lam * (dir x ρ y - c)| ≤ _
    rw [show ∀ u v : ℝ, lam * (u - c) - lam * (v - c) = lam * (u - v) from fun u v => by ring, abs_mul]
    exact mul_le_mul hlam h3 (abs_nonneg _) ((abs_nonneg _).trans hlam)
  · rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    gcongr

end CriticalFK.P93
