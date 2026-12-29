import MoT.S03F3
import MoT.S06O2A

/-! P155, part 1: the lateral field of the strip, smeared in the vertical direction by a smooth density,
is a continuous function. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped NNReal ENNReal Real ContDiff
namespace CriticalFK.P155

/-- The mode `n + 1`, smeared. -/
def smode (m : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ := ∫ h, m h * Real.cos (((n : ℝ) + 1) * (y + h))

section Mode
variable {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) (hc : HasCompactSupport m)
include hm hc

theorem smode_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n y, |smode m n y| ≤ C / ((n : ℝ) + 1) ^ 2 := by
  have d1 : ContDiff ℝ ∞ (deriv m) := ((contDiff_infty_iff_deriv).1 hm).2
  have d2 : ContDiff ℝ ∞ (deriv (deriv m)) := ((contDiff_infty_iff_deriv).1 d1).2
  have c1 : HasCompactSupport (deriv m) := hc.deriv
  have c2 : HasCompactSupport (deriv (deriv m)) := c1.deriv
  have ib : ∀ {f g : ℝ → ℝ}, Continuous f → HasCompactSupport f → Continuous g → Integrable (f * g) := fun hf hfc hg =>
    (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right
  refine ⟨∫ h, |deriv (deriv m) h|, integral_nonneg fun _ => abs_nonneg _, fun n y => ?_⟩
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  have s1 : ∀ h, HasDerivAt (fun h => Real.sin (N * (y + h)) / N) (Real.cos (N * (y + h))) h := fun h => by
    have e := (((hasDerivAt_id h).const_add y).const_mul N).sin.div_const N
    refine e.congr_deriv ?_
    simp only [id]; field_simp
  have s2 : ∀ h, HasDerivAt (fun h => -Real.cos (N * (y + h)) / N ^ 2) (Real.sin (N * (y + h)) / N) h := fun h => by
    have e := (((hasDerivAt_id h).const_add y).const_mul N).cos.neg.div_const (N ^ 2)
    refine e.congr_deriv ?_
    simp only [id]; field_simp
  have k0 : Continuous fun h => Real.cos (N * (y + h)) := by fun_prop
  have k1 : Continuous fun h => Real.sin (N * (y + h)) / N := by fun_prop
  have k2 : Continuous fun h => -Real.cos (N * (y + h)) / N ^ 2 := by fun_prop
  have e1 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := m) (v := fun h => Real.sin (N * (y + h)) / N)
    (fun h _ => (hm.differentiable (by simp) h).hasDerivAt) (fun h _ => s1 h) (ib hm.continuous hc k0) (ib d1.continuous c1 k1) (ib hm.continuous hc k1)
  have e2 := integral_mul_deriv_eq_deriv_mul_of_integrable (u := deriv m) (v := fun h => -Real.cos (N * (y + h)) / N ^ 2)
    (fun h _ => (d1.differentiable (by simp) h).hasDerivAt) (fun h _ => s2 h) (ib d1.continuous c1 k1) (ib d2.continuous c2 k2) (ib d1.continuous c1 k2)
  have e : smode m n y = ∫ h, deriv (deriv m) h * (-Real.cos (N * (y + h)) / N ^ 2) := by
    unfold smode
    rw [e1, e2, neg_neg]
  rw [e, ← integral_div]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    ((d2.continuous.abs.integrable_of_hasCompactSupport (c2.comp_left abs_zero)).div_const _) (ae_of_all _ fun h => ?_))
  show |deriv (deriv m) h * (-Real.cos (N * (y + h)) / N ^ 2)| ≤ |deriv (deriv m) h| / N ^ 2
  rw [abs_mul, abs_div, abs_neg, abs_of_pos (pow_pos hN0 2), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (by positivity)

theorem smode_cont (n : ℕ) : Continuous (smode m n) := by
  refine continuous_of_dominated (bound := fun h => |m h|) (fun y => (hm.continuous.mul (by fun_prop)).aestronglyMeasurable)
    (fun y => ae_of_all _ fun h => ?_) (hm.continuous.abs.integrable_of_hasCompactSupport (hc.comp_left abs_zero))
    (ae_of_all _ fun h => by fun_prop)
  rw [norm_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- **The smeared lateral field is a continuous function.** -/
theorem smear {a : ℕ → C(ℝ, ℝ)} {Y : HField} (H : S03F3.CosSeries a Y) : ∃ c : ℂ → ℝ, Continuous c ∧
    ∀ φ ψ : Test quantumStrip, (∀ z, ψ z = ∫ h, m h * φ (z - (h : ℂ) * Complex.I)) →
      S03F1.comp quantumStrip Complex.exp Y ψ = ∫ z, c z * φ z := by
  obtain ⟨C, hC, hb⟩ := smode_bound hm hc
  let b : ℕ → ℂ → ℝ := fun n z => a n z.re * smode m n z.im
  have bc : ∀ n, Continuous (b n) := fun n =>
    ((a n).continuous.comp Complex.continuous_re).mul ((smode_cont hm hc n).comp Complex.continuous_im)
  have key : ∀ R : ℝ, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n z, |z.re| ≤ R → ‖b n z‖ ≤ u n := fun R => by
    obtain ⟨M, h1, h2⟩ := H.tame R
    refine ⟨fun n => M n / ((n : ℝ) + 1) ^ 2 * C, h2.mul_right C, fun n z hz => ?_⟩
    have h3 := h1 n z.re hz
    show |a n z.re * smode m n z.im| ≤ _
    rw [abs_mul]
    calc _ ≤ M n * (C / ((n : ℝ) + 1) ^ 2) := mul_le_mul h3 (hb n _) (abs_nonneg _) ((abs_nonneg _).trans h3)
      _ = _ := by ring
  refine ⟨fun z => ∑' n, b n z, continuous_iff_continuousAt.2 fun z₀ => ?_, fun φ ψ hψ => ?_⟩
  · obtain ⟨u, hu, hub⟩ := key (|z₀.re| + 1)
    have hO : IsOpen {z : ℂ | |z.re| < |z₀.re| + 1} := isOpen_lt (by fun_prop) continuous_const
    exact (continuousOn_tsum (fun n => (bc n).continuousOn) hu fun n z (hz : |z.re| < _) => hub n z hz.le).continuousAt
      (hO.mem_nhds (by show |z₀.re| < _; linarith))
  · obtain ⟨R, hR0, hR⟩ := S03F1.exists_ball φ
    obtain ⟨u, hu, hub⟩ := key R
    have hφ0 : ∀ z : ℂ, R < |z.re| → φ z = 0 := fun z hz => hR z (hz.trans_le (Complex.abs_re_le_norm z))
    have hφc : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous
    have hφi : Integrable (φ : ℂ → ℝ) := S03F1.integrable_test φ
    -- one mode
    have h1 : ∀ n : ℕ, ∫ z, a n z.re * Real.cos (((n : ℝ) + 1) * z.im) * ψ z = ∫ z, b n z * φ z := fun n => by
      let F : ℂ → ℝ → ℝ := fun z h => a n z.re * Real.cos (((n : ℝ) + 1) * z.im) * (m h * φ (z - (h : ℂ) * Complex.I))
      have Fc : Continuous (Function.uncurry F) := by
        have := (a n).continuous; have := hm.continuous
        simp only [F, Function.uncurry_def]; fun_prop
      have Fs : HasCompactSupport (Function.uncurry F) := by
        have hK : IsCompact ((fun p : ℂ × ℝ => (p.1 + (p.2 : ℂ) * Complex.I, p.2)) '' (tsupport φ ×ˢ tsupport m)) :=
          (φ.hasCompactSupport.isCompact.prod hc.isCompact).image (by fun_prop)
        refine HasCompactSupport.intro hK fun p hp => ?_
        simp only [F, Function.uncurry_def]
        by_cases h2 : m p.2 = 0
        · rw [h2]; ring
        by_cases h3 : φ (p.1 - (p.2 : ℂ) * Complex.I) = 0
        · rw [h3]; ring
        exact absurd ⟨(p.1 - (p.2 : ℂ) * Complex.I, p.2), ⟨subset_tsupport _ h3, subset_tsupport _ h2⟩, by simp⟩ hp
      have Fi : Integrable (Function.uncurry F) (volume.prod volume) := Fc.integrable_of_hasCompactSupport Fs
      calc _ = ∫ z, ∫ h, F z h := by
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            show _ = ∫ h, F z h
            simp only [F]; rw [integral_const_mul, hψ]
        _ = ∫ h, ∫ z, F z h := integral_integral_swap Fi
        _ = ∫ h : ℝ, ∫ z : ℂ, F (z + (h : ℂ) * Complex.I) h := by
            refine integral_congr_ae (ae_of_all _ fun h => ?_)
            exact (integral_add_right_eq_self (fun z : ℂ => F z h) ((h : ℂ) * Complex.I)).symm
        _ = ∫ h, ∫ z, a n z.re * φ z * (m h * Real.cos (((n : ℝ) + 1) * (z.im + h))) := by
            refine integral_congr_ae (ae_of_all _ fun h => integral_congr_ae (ae_of_all _ fun z => ?_))
            simp [F]; ring
        _ = ∫ z, ∫ h, a n z.re * φ z * (m h * Real.cos (((n : ℝ) + 1) * (z.im + h))) := by
            refine (integral_integral_swap ?_).symm
            have c1 : Continuous (Function.uncurry fun (z : ℂ) (h : ℝ) =>
                a n z.re * φ z * (m h * Real.cos (((n : ℝ) + 1) * (z.im + h)))) := by
              have := (a n).continuous; have := hm.continuous
              simp only [Function.uncurry_def]; fun_prop
            refine c1.integrable_of_hasCompactSupport (HasCompactSupport.intro
              (φ.hasCompactSupport.isCompact.prod hc.isCompact) fun p hp => ?_)
            simp only [Function.uncurry_def]
            by_cases h2 : φ p.1 = 0
            · rw [h2]; ring
            by_cases h3 : m p.2 = 0
            · rw [h3]; ring
            exact absurd ⟨subset_tsupport _ h2, subset_tsupport _ h3⟩ hp
        _ = _ := by
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            show ∫ h, a n z.re * φ z * _ = _
            rw [integral_const_mul]; simp only [b, smode]; ring
    have h2 := S03F3.chart_half (V := quantumStrip) (fun z hz => S06O2.mem_strip.1 hz) H ψ
    simp only [h1] at h2
    refine h2.unique ?_
    have h3 : ∀ n, ∀ z, ‖b n z * φ z‖ ≤ u n * |φ z| := fun n z => by
      rw [norm_mul]
      by_cases hz : |z.re| ≤ R
      · exact mul_le_mul_of_nonneg_right (hub n z hz) (abs_nonneg _)
      · rw [hφ0 z (not_le.1 hz)]; simp
    have h4 : ∀ n, Integrable fun z => b n z * φ z := fun n =>
      ((bc n).mul hφc).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    have h5 := hasSum_integral_of_summable_integral_norm h4 (Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => (integral_mono (h4 n).norm (hφi.abs.const_mul (u n)) (h3 n)).trans_eq
        (integral_const_mul _ _)) (hu.mul_right _))
    have h6 : ∫ z, (∑' n, b n z) * φ z = ∫ z, ∑' n, b n z * φ z :=
      integral_congr_ae (ae_of_all _ fun z => (tsum_mul_right (f := fun n => b n z) (a := φ z)).symm)
    rw [h6]
    exact h5

end Mode
end CriticalFK.P155
