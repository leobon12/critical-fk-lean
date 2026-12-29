import CriticalFK.P110Col
import MoT.S22G8I

/-! P110: the averages of the lateral field over vertical segments tend to zero, at all places at the same time. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Real ContDiff
namespace CriticalFK.P110
open CriticalFK.S04 Lib.N76_1Fin Lib.N76_1CirclePatch Lib.N76_1CircleRead

theorem cos_col {n : ℕ} {c s : ℝ} (hc0 : 0 < c) (hc : c < π / 2) (hs : |s| ≤ c) :
    |∫ a in Ioo c (π - c), Real.cos (((n : ℝ) + 1) * (a + s))| ≤ min (2 / ((n : ℝ) + 1)) (2 * c) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ a in c..(π - c), Real.cos (((n : ℝ) + 1) * (a + s)) =
      Real.sin (((n : ℝ) + 1) * (π - c + s)) / ((n : ℝ) + 1) - Real.sin (((n : ℝ) + 1) * (c + s)) / ((n : ℝ) + 1) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun a => Real.sin (((n : ℝ) + 1) * (a + s)) / ((n : ℝ) + 1)) (fun x _ => ?_)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h2 := ((Real.hasDerivAt_sin (((n : ℝ) + 1) * (x + s))).comp x
      (((hasDerivAt_id x).add_const s).const_mul ((n : ℝ) + 1))).div_const ((n : ℝ) + 1)
    exact h2.congr_deriv (by rw [mul_one, mul_div_assoc, div_self hn.ne', mul_one])
  have h2 : |Real.sin (((n : ℝ) + 1) * (π - c + s))| = |Real.sin (((n : ℝ) + 1) * (s - c))| := by
    have e : ((n : ℝ) + 1) * (π - c + s) = ((n : ℝ) + 1) * (s - c) + ((n + 1 : ℕ) : ℝ) * π := by push_cast; ring
    rw [e, Real.sin_add_nat_mul_pi, abs_mul]
    simp
  rw [h1]
  have hs' := abs_le.1 hs
  refine (abs_sub _ _).trans (le_min ?_ ?_)
  · rw [abs_div, abs_div, abs_of_pos hn, ← add_div]
    gcongr
    linarith [Real.abs_sin_le_one (((n : ℝ) + 1) * (π - c + s)), Real.abs_sin_le_one (((n : ℝ) + 1) * (c + s))]
  · rw [abs_div, abs_div, abs_of_pos hn, h2, ← add_div, div_le_iff₀ hn]
    have q1 := Real.abs_sin_le_abs (x := ((n : ℝ) + 1) * (s - c))
    have q2 := Real.abs_sin_le_abs (x := ((n : ℝ) + 1) * (c + s))
    rw [abs_mul, abs_of_pos hn, abs_of_nonpos (by linarith : s - c ≤ 0)] at q1
    rw [abs_mul, abs_of_pos hn, abs_of_nonneg (by linarith : 0 ≤ c + s)] at q2
    nlinarith

/-- One mode on the integral of a kernel along a vertical segment. -/
theorem mode_col {K : ℂ → ℝ} (hKc : Continuous K) (hKp : ∀ w, 0 ≤ K w) (hK1 : ∫ w, K w = 1) {ρ c : ℝ} (hρ : 0 < ρ)
    (hρc : ρ < c) (hc : c < π / 2) (hK0 : ∀ w, ρ < ‖w‖ → K w = 0) (u : ℝ) {b : ℝ → ℝ} (hb : Continuous b) {A : ℝ}
    (hA : ∀ x, |x - u| ≤ c → |b x| ≤ A) (n : ℕ) :
    |∫ z : ℂ, b z.re * Real.cos (((n : ℝ) + 1) * z.im) * ∫ a in Ioo c (π - c), K (z - pp u a)| ≤
      A * min (2 / ((n : ℝ) + 1)) (2 * c) := by
  set S := Ioo c (π - c)
  set f : ℂ → ℝ := fun z => b z.re * Real.cos (((n : ℝ) + 1) * z.im) with hf
  have hfc : Continuous f := by fun_prop
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA u (by simpa using (hρ.trans hρc).le))
  have hKs : HasCompactSupport K := HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) ρ) fun w hw =>
    hK0 w (by simpa using hw)
  have hKi : Integrable K := hKc.integrable_of_hasCompactSupport hKs
  have hSf : IsFiniteMeasure ((volume : Measure ℝ).restrict S) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  have h1 : ∫ z : ℂ, f z * ∫ a in S, K (z - pp u a) = ∫ a in S, ∫ z : ℂ, f z * K (z - pp u a) := by
    simp_rw [← integral_const_mul]
    refine integral_integral_swap ?_
    have hc2 : Continuous fun p : ℂ × ℝ => f p.1 * K (p.1 - pp u p.2) :=
      (hfc.comp continuous_fst).mul (hKc.comp (continuous_fst.sub ((pp_cont u).comp continuous_snd)))
    let D : Set ℂ := (fun q : ℂ × ℝ => q.1 + pp u q.2) '' (Metric.closedBall (0 : ℂ) ρ ×ˢ Icc c (π - c))
    have hD : IsCompact D := ((isCompact_closedBall _ _).prod isCompact_Icc).image
      (continuous_fst.add ((pp_cont u).comp continuous_snd))
    have hi : IntegrableOn (fun p : ℂ × ℝ => f p.1 * K (p.1 - pp u p.2)) (D ×ˢ Icc c (π - c))
        ((volume : Measure ℂ).prod volume) := hc2.continuousOn.integrableOn_compact (hD.prod isCompact_Icc)
    have hi2 : IntegrableOn (fun p : ℂ × ℝ => f p.1 * K (p.1 - pp u p.2)) (univ ×ˢ S)
        ((volume : Measure ℂ).prod volume) := by
      refine hi.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Ioo) fun p hp => ?_
      have hp2 : p.2 ∈ Icc c (π - c) := Ioo_subset_Icc_self hp.1.2
      rw [hK0 _ (not_le.1 fun h' => hp.2 ⟨⟨(p.1 - pp u p.2, p.2), ⟨by simpa using h', hp2⟩, by simp⟩, hp2⟩), mul_zero]
    have e : (volume : Measure ℂ).prod ((volume : Measure ℝ).restrict S) =
        ((volume : Measure ℂ).prod volume).restrict (univ ×ˢ S) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    show Integrable (fun p : ℂ × ℝ => f p.1 * K (p.1 - pp u p.2)) _
    rw [e]; exact hi2
  have h2 : ∀ a, ∫ z : ℂ, f z * K (z - pp u a) = ∫ w : ℂ, f (w + pp u a) * K w := fun a => by
    rw [← integral_add_right_eq_self _ (pp u a)]
    simp
  have h3 : ∫ a in S, ∫ w : ℂ, f (w + pp u a) * K w = ∫ w : ℂ, ∫ a in S, f (w + pp u a) * K w := by
    refine integral_integral_swap ?_
    have hc2 : Continuous fun p : ℝ × ℂ => f (p.2 + pp u p.1) * K p.2 :=
      (hfc.comp (continuous_snd.add ((pp_cont u).comp continuous_fst))).mul (hKc.comp continuous_snd)
    have hi : IntegrableOn (fun p : ℝ × ℂ => f (p.2 + pp u p.1) * K p.2) (Icc c (π - c) ×ˢ Metric.closedBall 0 ρ)
        ((volume : Measure ℝ).prod volume) :=
      hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
    have hi2 : IntegrableOn (fun p : ℝ × ℂ => f (p.2 + pp u p.1) * K p.2) (S ×ˢ univ)
        ((volume : Measure ℝ).prod volume) := by
      refine hi.of_forall_sdiff_eq_zero (measurableSet_Ioo.prod MeasurableSet.univ) fun p hp => ?_
      rw [hK0 _ (not_le.1 fun h' => hp.2 ⟨Ioo_subset_Icc_self hp.1.1, by simpa using h'⟩), mul_zero]
    have e : ((volume : Measure ℝ).restrict S).prod (volume : Measure ℂ) =
        ((volume : Measure ℝ).prod volume).restrict (S ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    show Integrable (fun p : ℝ × ℂ => f (p.2 + pp u p.1) * K p.2) _
    rw [e]; exact hi2
  have h4 : ∀ w : ℂ, ∫ a in S, f (w + pp u a) * K w =
      b (w.re + u) * K w * ∫ a in S, Real.cos (((n : ℝ) + 1) * (a + w.im)) := fun w => by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [hf, Complex.add_re, Complex.add_im, pp_re, pp_im]
    rw [add_comm w.im a]; ring
  change |∫ z : ℂ, f z * ∫ a in S, K (z - pp u a)| ≤ _
  rw [h1]
  simp_rw [h2]
  rw [h3]
  simp_rw [h4]
  rw [← Real.norm_eq_abs]
  set M := A * min (2 / ((n : ℝ) + 1)) (2 * c)
  refine (norm_integral_le_of_norm_le (hKi.const_mul M) (ae_of_all _ fun w => ?_)).trans
    (by rw [integral_const_mul, hK1, mul_one])
  by_cases hw : ρ < ‖w‖
  · rw [hK0 w hw]; simp
  · have hw' := not_lt.1 hw
    have q1 : |b (w.re + u)| ≤ A := hA _ (by
      rw [add_sub_cancel_right]; exact (Complex.abs_re_le_norm w).trans (hw'.trans hρc.le))
    have q2 := cos_col (n := n) (hρ.trans hρc) hc ((Complex.abs_im_le_norm w).trans (hw'.trans hρc.le))
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hKp w)]
    have q3 : 0 ≤ min (2 / ((n : ℝ) + 1)) (2 * c) := (abs_nonneg _).trans q2
    calc |b (w.re + u)| * K w * _ ≤ A * K w * min (2 / ((n : ℝ) + 1)) (2 * c) :=
          mul_le_mul (mul_le_mul_of_nonneg_right q1 (hKp w)) q2 (abs_nonneg _) (mul_nonneg hA0 (hKp w))
      _ = M * K w := by simp only [M]; ring

end CriticalFK.P110
