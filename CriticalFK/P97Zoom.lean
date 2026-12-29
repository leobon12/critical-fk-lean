import CriticalFK.P95Pin
import CriticalFK.P52Weyl
import CriticalFK.P53Covariance
import LQGMetric.Field.CircleAvgAffine

/-!
# P97: the pinned field seen at a small real scale

`zoom s x h = h(s · + x) - h_s(x)` is again a normalized whole-plane field.  The even part of the
zoomed field is the pinned field near `x`, up to one circle average.  So after rescaling, the mass
of a cell is an explicit exponential times a mass whose law does not depend on the scale.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03F1
open LQGMetric (circleAvg affineComp testAffinePull)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P97
open P95 (fold star_top)

def zoom (s x : ℝ) (h : PlaneField) : PlaneField :=
  LQGMetric.addConst (affineComp s (x : ℂ) h) (-circleAvg h s (x : ℂ))

theorem zoom_normalized {s : ℝ} (hs : 0 < s) (x : ℝ) :
    LQGMetric.IsNormalizedWPGFF (zoom s x) S01.wholePlaneLaw := by
  have hh := P40.wholePlaneLaw_normalized
  have hg := hh.1.affineComp hs (x : ℂ)
  have hm : Measurable fun h : PlaneField => -circleAvg h s (x : ℂ) :=
    (LQGMetric.measurable_circleAvg_left s (x : ℂ)).neg
  refine ⟨hg.addConst hm, ?_⟩
  filter_upwards [LQGMetric.CircleAvg.ae_circleAvg_addConst_one_zero hg,
    LQGMetric.CircleAvg.ae_circleAvg_affineComp hh.1 hs (x : ℂ)] with h h1 h2
  show circleAvg (LQGMetric.addConst (affineComp s (x : ℂ) h) (-circleAvg h s (x : ℂ))) 1 0 = 0
  have h1' := h1 (-circleAvg h s (x : ℂ))
  simp only [id] at h1' h2
  rw [h1', h2]
  ring

theorem measurable_zoom {s : ℝ} (hs : 0 < s) (x : ℝ) : Measurable (zoom s x) :=
  (zoom_normalized hs x).1.measurable

/-- **Scale and translation invariance.** -/
theorem zoom_law {s : ℝ} (hs : 0 < s) (x : ℝ) :
    S01.wholePlaneLaw.map (zoom s x) = S01.wholePlaneLaw :=
  ((gauss_circ_iff (measurable_zoom hs x)).2 (zoom_normalized hs x)).map_eq

/-- The real chart `z ↦ s z + x`. -/
def aff (s x : ℝ) (z : ℂ) : ℂ := (s : ℂ) * z + (x : ℂ)

theorem aff_im (s x : ℝ) (z : ℂ) : (aff s x z).im = s * z.im := by simp [aff]
theorem aff_re (s x : ℝ) (z : ℂ) : (aff s x z).re = s * z.re + x := by simp [aff]

theorem aff_inv {s : ℝ} (hs : 0 < s) (x : ℝ) (w : ℂ) : aff s x ((w - x) / s) = w := by
  have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  unfold aff; field_simp; ring

theorem continuous_aff (s x : ℝ) : Continuous (aff s x) := by unfold aff; fun_prop

theorem aff_onto {s : ℝ} (hs : 0 < s) (x : ℝ) : ConfOnto (aff s x) hWin hWin := by
  have hd : Differentiable ℂ (aff s x) := by unfold aff; fun_prop
  refine ⟨hd.differentiableOn, fun z hz => ?_, fun z _ w _ h => ?_, fun w hw => ?_⟩
  · show 0 < (aff s x z).im
    rw [aff_im]; exact mul_pos hs hz
  · exact mul_left_cancel₀ (show (s : ℂ) ≠ 0 by exact_mod_cast hs.ne') (add_right_cancel h)
  · refine ⟨(w - x) / s, ?_, aff_inv hs x w⟩
    show 0 < ((w - x) / s : ℂ).im
    have h1 := aff_im s x ((w - x) / s)
    rw [aff_inv hs] at h1
    have hw' : 0 < w.im := hw
    rw [h1] at hw'
    exact (pos_iff_pos_of_mul_pos hw').1 hs

theorem deriv_aff (s x : ℝ) (z : ℂ) : deriv (aff s x) z = s := by
  have : HasDerivAt (aff s x) ((s : ℂ) * 1) z := ((hasDerivAt_id z).const_mul _).add_const _
  rw [this.deriv, mul_one]

/-- **The pinned field in the zoomed chart** is the even part of the zoomed field plus the pinned
average at that scale. -/
theorem comp_fold {s : ℝ} (hs : 0 < s) (x : ℝ) (h : PlaneField) :
    comp hWin (aff s x) (restrictField hWin (fold h)) =
      shift (evenFld hWin (zoom s x h)) (√2 * (circleAvg h s (x : ℂ) - circleAvg h 4 0)) := by
  have hc := (aff_onto hs x).conf
  refine S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have hψ' : ∀ w : ℂ, ψ w = (s ^ 2)⁻¹ * φ ((w - x) / s) := by
    intro w
    by_cases hw : w ∈ points hWin
    · obtain ⟨z, hz, rfl⟩ := (aff_onto hs x).2.surjOn hw
      have h1 := hψ.2 z hz
      rw [deriv_aff, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
      have h2 : (aff s x z - x) / s = z := by
        have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
        unfold aff; field_simp; ring
      rw [h2, ← h1]
      field_simp
    · rw [test_off ψ hw, test_off φ, mul_zero]
      intro hz
      exact hw (by rw [← aff_inv hs x w]; exact hc.maps hz)
  have e1 : evenTest (⊤ : Window) (asTest ⊤ ψ) =
      (s ^ 2)⁻¹ • testAffinePull s (x : ℂ) (evenTest (⊤ : Window) φ) := by
    refine DFunLike.ext _ _ fun w => ?_
    show (√2)⁻¹ * (asTest ⊤ (asTest ⊤ ψ) w + asTest ⊤ (fun z => asTest ⊤ ψ (star z)) w) =
      (s ^ 2)⁻¹ * testAffinePull s (x : ℂ) (evenTest (⊤ : Window) φ) w
    rw [LQGMetric.testAffinePull_apply _ _ hs.ne', asTest_apply le_rfl, exists_flip star_top le_rfl,
      asTest_apply le_top, asTest_apply le_top, hψ', hψ']
    show _ = (s ^ 2)⁻¹ * ((√2)⁻¹ * (asTest ⊤ φ ((w - x) / s) +
      asTest ⊤ (fun z => φ (star z)) ((w - x) / s)))
    rw [asTest_apply le_top, exists_flip star_top le_top]
    have : star ((w - x) / s : ℂ) = (star w - x) / s := by simp
    rw [this]; ring
  have e2 : ∫ w, evenTest (⊤ : Window) (asTest ⊤ ψ) w = √2 * ∫ z, φ z := by
    rw [integral_evenTest star_top le_rfl]
    have h1 : ∫ w, asTest (⊤ : Window) ψ w = ∫ w, ψ w :=
      integral_congr_ae (Eventually.of_forall fun w => asTest_apply le_top ψ w)
    have h2 := hψ.integral hc.diff hc.inj hc.maps fun _ => 1
    simp only [one_mul] at h2
    rw [h1, h2, ← mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  have e3 : ∫ w, evenTest (⊤ : Window) φ w = √2 * ∫ z, φ z := by
    rw [integral_evenTest star_top le_top, ← mul_assoc]
    congr 1
    rw [inv_mul_eq_div, div_eq_iff (by positivity), Real.mul_self_sqrt (by norm_num)]
  have l1 : comp hWin (aff s x) (restrictField hWin (fold h)) φ =
      h (evenTest (⊤ : Window) (asTest ⊤ ψ)) + -circleAvg h 4 0 * (√2 * ∫ z, φ z) := by
    unfold comp
    rw [hψ.apply hc.diff hc.inj hc.maps continuousOn_const, restrict_eval le_top, fold,
      evenFld_eval star_top le_rfl, shift_eval, e2]
    simp
  rw [l1, shift_eval, evenFld_eval star_top le_top]
  show _ = LQGMetric.addConst (affineComp s (x : ℂ) h) (-circleAvg h s (x : ℂ)) _ + _
  rw [LQGMetric.GFFInv.addConst_apply, LQGMetric.GFFInv.affineComp_apply, e1, map_smul,
    smul_eq_mul, show (∫ y, (evenTest (⊤ : Window) φ : ℂ → ℝ) y) = _ from e3]
  ring

/-- **Exact scaling of the mass.** -/
theorem mass_zoom {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2) {s : ℝ} (hs : 0 < s) (x : ℝ) {h : PlaneField}
    (H : Sk03.AreaGood γ (restrictField hWin (fold h))) {S : Set ℂ} (hS : MeasurableSet S) :
    S04.halfAreaBelow γ (fold h) S =
      ENNReal.ofReal (Real.exp (γ * (√2 * (circleAvg h s (x : ℂ) - circleAvg h 4 0) +
        Q γ * Real.log s))) *
      S01.normalizedChaos γ (evenFld hWin (zoom s x h)) (aff s x ⁻¹' S) := by
  have h1 := P53.normalizedChaos_map_conf (aff_onto hs x) hγ H
  set a := √2 * (circleAvg h s (x : ℂ) - circleAvg h 4 0)
  have h2 : chg γ hWin (aff s x) (restrictField hWin (fold h)) =
      evenFld hWin (zoom s x h) + regular hWin (fun _ => a) +
        regular hWin (fun _ => Q γ * Real.log s) := by
    rw [S03S2.chg_eq γ (aff_onto hs x).conf, comp_fold hs]
    congr 1
    refine congrArg _ (funext fun z => ?_)
    simp [corr, deriv_aff, abs_of_pos hs]
  have h3 : S01.normalizedChaos γ (chg γ hWin (aff s x) (restrictField hWin (fold h))) =
      ENNReal.ofReal (Real.exp (γ * (a + Q γ * Real.log s))) •
        S01.normalizedChaos γ (evenFld hWin (zoom s x h)) := by
    rw [h2, P52.normalizedChaos_weyl γ _ continuousOn_const,
      P52.normalizedChaos_weyl γ _ continuousOn_const, withDensity_const, withDensity_const,
      smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  unfold S04.halfAreaBelow
  rw [← h1, Measure.map_apply (continuous_aff s x).measurable hS, h3]
  rfl

end CriticalFK.P97
