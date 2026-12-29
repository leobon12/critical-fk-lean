import CriticalFK.P280Rule
import MoT.S03A12B
import MoT.S03A6B
import MoT.S03F3M

/-! P280, 7: the lateral field may be moved by the multiples of one odd function, positive on the positive ray and bounded on the line; the laws
stay equivalent (Cameron–Martin). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P280
open CriticalFK.S41
open MoT.S03A12 (potL tilt_shift ker_add cont_edge loc_edge cutK)
open MoT.S03A5 (ex)

/-- The continuous part of the lateral kernel. -/
def gl (z w : ℂ) : ℝ := 2 * S03A6B.lm z w

theorem gl_cont : Cont2 gl Dom := ContinuousOn.const_mul (S03A6B.lm_cont S03A6B.half_ne0) 2 

theorem exists_bump : ∃ χ : HTest, (∀ z, 0 ≤ χ z) ∧ (∀ z, χ z ≠ 0 → 1 / 2 ≤ z.re ∧ 1 / 2 ≤ z.im ∧ ‖z‖ ≤ 3) ∧ 0 < volume {z | χ z ≠ 0} := by
  let q : ℂ := 1 + Complex.I
  let β : ContDiffBump q := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hball : ∀ z ∈ Metric.closedBall q (1 / 2), 1 / 2 ≤ z.re ∧ 1 / 2 ≤ z.im ∧ ‖z‖ ≤ 3 := fun z hz => by
    have h1 : ‖z - q‖ ≤ 1 / 2 := by rw [← dist_eq_norm]; exact hz
    have h2 := abs_le.1 ((Complex.abs_re_le_norm (z - q)).trans h1)
    have h3 := abs_le.1 ((Complex.abs_im_le_norm (z - q)).trans h1)
    simp only [q, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.I_re,
      Complex.I_im] at h2 h3
    refine ⟨by linarith [h2.1], by linarith [h3.1], ?_⟩
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ 3 := by rw [abs_of_nonneg (by linarith [h2.1]), abs_of_nonneg (by linarith [h3.1])]; linarith [h2.2, h3.2]
  refine ⟨⟨fun z => β z, β.contDiff, β.hasCompactSupport, ?_⟩, fun z => β.nonneg, fun z hz => ?_, ?_⟩
  · show tsupport (fun z => β z) ⊆ _
    rw [β.tsupport_eq]
    intro z hz
    show 0 < z.im
    linarith [(hball z hz).2.1]
  · refine hball z (Metric.ball_subset_closedBall ?_)
    have : z ∈ Function.support β := hz
    rwa [β.support_eq] at this
  · show 0 < volume (Function.support β)
    rw [β.support_eq]
    exact Metric.measure_ball_pos _ _ (by norm_num)

/-- The difference of the kernel at two reflected points. -/
def odd (x : ℝ) (w : ℂ) : ℝ := 2 * (Real.log ‖w + x‖ - Real.log ‖w - x‖)

theorem kernel_odd (x : ℝ) (w : ℂ) : edgeKer gl w x - edgeKer gl (-star w) x = odd x w := by
  have h1 : ‖-star w - (x : ℂ)‖ = ‖w + x‖ := by
    rw [← norm_neg, ← norm_star (w + x)]; congr 1; simp; ring
  unfold edgeKer S03F1.kerH gl S03A6B.lm odd
  rw [show star (x : ℂ) = x from Complex.conj_ofReal x, h1, norm_neg, norm_star]
  ring

theorem odd_bound {x : ℝ} {w : ℂ} (h : 1 / 2 ≤ w.im) (h3 : ‖w‖ ≤ 3) : |odd x w| ≤ 2 * Real.log 13 := by
  have lo : ∀ y : ℝ, 1 / 2 ≤ ‖w + y‖ := fun y => by
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    simp only [Complex.add_im, Complex.ofReal_im, add_zero]
    exact h.trans (le_abs_self _)
  have e : ‖w - (x : ℂ)‖ = ‖w + ((-x : ℝ) : ℂ)‖ := by push_cast; rw [sub_eq_add_neg]
  have key : ∀ y : ℝ, Real.log ‖w + y‖ ≤ Real.log 13 + Real.log ‖w + ((-y : ℝ) : ℂ)‖ := fun y => by
    have h1 := lo (-y)
    have h2 := lo y
    rw [← Real.log_mul (by norm_num) (by linarith)]
    refine Real.log_le_log (by linarith) ?_
    have h4 : ‖w + (y : ℂ)‖ ≤ ‖w + ((-y : ℝ) : ℂ)‖ + 2 * ‖w‖ := by
      calc ‖w + (y : ℂ)‖ = ‖-(w + ((-y : ℝ) : ℂ)) + 2 * w‖ := by congr 1; push_cast; ring
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_neg, norm_mul]; norm_num)
    linarith
  have h1 := key x
  have h2 := key (-x)
  rw [neg_neg] at h2
  unfold odd
  rw [abs_mul, abs_two, e]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) two_pos.le <;> linarith

theorem odd_pos {x : ℝ} (hx : 0 < x) {w : ℂ} (h : 0 < w.re) (h' : 0 < w.im) : 0 < odd x w := by
  have h0 : w - x ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0
    simp at this; linarith
  refine mul_pos two_pos (sub_pos.2 (Real.log_lt_log (norm_pos_iff.2 h0) ?_))
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [mul_pos h hx]

theorem odd_neg (x : ℝ) (w : ℂ) : odd (-x) w = -odd x w := by
  unfold odd; push_cast; rw [sub_neg_eq_add, ← sub_eq_add_neg]; ring

theorem ex_pos' (x : ℝ) : ex x ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- **The function.** -/
theorem exists_shift : ∃ (k : ℂ → ℝ) (B : ℝ), ContinuousOn k Dom ∧ (∀ x : ℝ, 0 < x → 0 < k x) ∧ (∀ x : ℝ, x < 0 → k x < 0) ∧
    (∀ x : ℝ, x ≠ 0 → |k x| ≤ B) ∧ ∀ t : ℝ, lat.map (fun Y => Y + regular hWin fun z => t * k z) ≪ lat ∧
      lat ≪ lat.map (fun Y => Y + regular hWin fun z => t * k z) := by
  obtain ⟨χ, h0, hs, hv⟩ := exists_bump
  obtain ⟨χ', hχ', -⟩ := S03F3.flip_eval 0 χ
  let ψ : HTest := χ - χ'
  have hψ : ∀ z, ψ z = χ z - χ' z := fun z => rfl
  have hUS : points hWin ⊆ Dom := subset_union_left
  have hc : ContinuousOn (potL (edgeKer gl) ψ) Dom := cont_edge hUS gl_cont ψ
  have hint : ∀ {x : ℝ}, x ≠ 0 → ∀ φ : HTest, Integrable fun w => edgeKer gl w x * φ w := fun {x} hx φ =>
    S03F4.integrable_mul_test (loc_edge hUS gl_cont (z := (x : ℂ)) (Or.inr ⟨x, hx, rfl⟩)) φ
  have hχi : Integrable fun w => χ w := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hmo : ∀ x : ℝ, Measurable (odd x) := fun x => by unfold odd; fun_prop
  have hbd : ∀ (x : ℝ) w, ‖odd x w * χ w‖ ≤ 2 * Real.log 13 * χ w := fun x w => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (h0 w)]
    by_cases hw : χ w = 0
    · rw [hw]; simp
    · exact mul_le_mul_of_nonneg_right (odd_bound (hs w hw).2.1 (hs w hw).2.2) (h0 w)
  have hoi : ∀ x : ℝ, Integrable fun w => odd x w * χ w := fun x =>
    (hχi.const_mul _).mono' ((hmo x).mul χ.continuous.measurable).aestronglyMeasurable (ae_of_all _ (hbd x))
  -- values on the line
  have hval : ∀ {x : ℝ}, x ≠ 0 → potL (edgeKer gl) ψ x = ∫ w, odd x w * χ w := fun {x} hx => by
    have h1 : Integrable fun w => edgeKer gl (-star w) x * χ w := by
      refine ((hint hx χ).sub (hoi x)).congr (ae_of_all _ fun w => ?_)
      simp only [Pi.sub_apply, ← kernel_odd]; ring
    have h2 : ∫ w, edgeKer gl w x * χ' w = ∫ w, edgeKer gl (-star w) x * χ w := by
      rw [← S03F3.integral_flip]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hχ', star_neg, star_star, neg_neg]
    unfold potL
    calc ∫ w, edgeKer gl w x * ψ w = ∫ w, (edgeKer gl w x * χ w - edgeKer gl w x * χ' w) := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [hψ]; ring
      _ = ∫ w, (edgeKer gl w x * χ w - edgeKer gl (-star w) x * χ w) := by
          rw [integral_sub (hint hx χ) (hint hx χ'), h2, ← integral_sub (hint hx χ) h1]
      _ = _ := integral_congr_ae (ae_of_all _ fun w => by simp only [← kernel_odd]; ring)
  have hpos : ∀ x : ℝ, 0 < x → 0 < ∫ w, odd x w * χ w := fun x hx => by
    have hp : ∀ w, χ w ≠ 0 → 0 < odd x w := fun w hw => odd_pos hx (by linarith [(hs w hw).1]) (by linarith [(hs w hw).2.1])
    rw [integral_pos_iff_support_of_nonneg (fun w => ?_) (hoi x)]
    · refine hv.trans_le (measure_mono fun w hw => ?_)
      exact mul_ne_zero (hp w hw).ne' hw
    · by_cases hw : χ w = 0
      · simp [hw]
      · exact mul_nonneg (hp w hw).le (h0 w)
  refine ⟨potL (edgeKer gl) ψ, 2 * Real.log 13 * ∫ w, χ w, hc, fun x hx => by rw [hval hx.ne']; exact hpos x hx, fun x hx => ?_,
    fun x hx => ?_, fun t => ?_⟩
  · have h1 := hpos (-x) (by linarith)
    simp only [odd_neg, neg_mul, integral_neg] at h1
    rw [hval hx.ne]; linarith
  · rw [hval hx, ← Real.norm_eq_abs, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (hχi.const_mul _) (ae_of_all _ (hbd x))
  · have e : potL (edgeKer gl) (t • ψ : HTest) = fun z => t * potL (edgeKer gl) ψ z := by
      funext z
      unfold potL
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      show edgeKer gl w z * (t * ψ w) = _
      ring
    have hK' := ker_add (S03F1.ker_kerH hWin) (g := gl)
      (fun z _ w _ => by unfold gl S03A6B.lm; rw [max_comm]) (gl_cont.mono (prod_mono hUS hUS))
    obtain ⟨c, hc'⟩ := tilt_shift hK' (fun z hz w hw => by simp only [edgeKer, cutK, ite_eq_left (And.intro hz hw)]; rfl) S03A6B.gauss_latH
      (t • ψ : HTest) ((cont_edge hUS gl_cont _).mono hUS |>.locallyIntegrableOn hWin.isOpen.measurableSet)
    change ∀ G : HField → ℝ≥0∞, Measurable G → ∫⁻ h, ex (h (t • ψ : HTest)) * G h ∂lat =
      ex c * ∫⁻ h, G (h + regular hWin (potL (edgeKer gl) (t • ψ : HTest))) ∂lat at hc'
    rw [e] at hc'
    set S : HField → HField := fun Y => Y + regular hWin fun z => t * potL (edgeKer gl) ψ z with hS
    have mS : Measurable S := Lib.N25_2.measurable_add_fld _
    have me : Measurable fun h : HField => ex (h (t • ψ : HTest)) := S03A5.measurable_ex.comp (S03F1.measurable_eval _)
    have key : ∀ A, MeasurableSet A → (lat A = 0 ↔ lat (S ⁻¹' A) = 0) := fun A hA => by
      have h1 := hc' (A.indicator 1) (measurable_one.indicator hA)
      have h2 : ∫⁻ h, A.indicator (1 : HField → ℝ≥0∞) (S h) ∂lat = lat (S ⁻¹' A) := lintegral_indicator_one (mS hA)
      rw [h2] at h1
      have h3 : ∫⁻ h, ex (h (t • ψ : HTest)) * A.indicator (1 : HField → ℝ≥0∞) h ∂lat = 0 ↔ lat A = 0 := by
        have hh : Measurable fun h : HField => ex (h (t • ψ : HTest)) * A.indicator (1 : HField → ℝ≥0∞) h := me.mul (measurable_one.indicator hA)
        rw [lintegral_eq_zero_iff hh]
        change (∀ᵐ h ∂lat, _ = (0 : ℝ≥0∞)) ↔ _
        rw [ae_iff]
        refine Eq.congr (congrArg _ ?_) rfl
        ext h
        by_cases hh : h ∈ A <;> simp [hh, ex_pos']
      rw [← h3, h1, mul_eq_zero, or_iff_right (ex_pos' c)]
    constructor
    · refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
      rw [Measure.map_apply mS hA]; exact (key A hA).1 h
    · refine Measure.AbsolutelyContinuous.mk fun A hA h => ?_
      rw [Measure.map_apply mS hA] at h; exact (key A hA).2 h

end CriticalFK.P280
