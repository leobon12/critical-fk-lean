import CriticalFK.P33Decay
import CriticalFK.P33Compare
import CriticalFK.P34Switch

/-! One coordinate of the peeling walk after `n` steps charges no point with more than
`C / (n log n)`. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P264
open P33

/-- The integral of a two sided exponential. -/
lemma integral_exp_abs {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => Real.exp (-(b * |x|))) ∧ ∫ x : ℝ, Real.exp (-(b * |x|)) = 2 / b := by
  have h : ∫ x : ℝ, Real.exp (-(b * |x|)) = 2 / b := by
    rw [integral_comp_abs (f := fun x => Real.exp (-(b * x)))]
    have := integral_exp_mul_Ioi (a := -b) (by linarith) 0
    simp only [neg_mul, mul_zero, Real.exp_zero] at this
    rw [this]; field_simp
  refine ⟨by_contra fun hn => ?_, h⟩
  rw [integral_undef hn] at h
  exact absurd h (by positivity)

lemma rate_split {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) {θ : ℝ} (hθ : |θ| ≤ Real.pi) :
    Real.exp (-(c * n * rate θ)) ≤
      Real.exp (-(c * n * (1 + Real.log n / 2) * |θ|)) + Real.exp (-(c * Real.sqrt n)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by linarith)
  have hss := Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ n)
  rcases (abs_nonneg θ).eq_or_lt with h0 | h0
  · have : rate θ = 0 := by unfold rate; rw [← h0]; simp
    rw [this, ← h0]; simp; positivity
  have hpi : 0 ≤ Real.log (Real.pi / |θ|) := Real.log_nonneg (by rwa [le_div_iff₀ h0, one_mul])
  rcases le_or_gt (|θ| * Real.sqrt n) 1 with h | h
  · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 (neg_le_neg ?_)) (Real.exp_pos _).le
    have h1 : Real.log n / 2 ≤ Real.log (Real.pi / |θ|) := by
      rw [← Real.log_sqrt (by linarith)]
      refine Real.log_le_log hs ?_
      rw [le_div_iff₀ h0]; nlinarith [Real.two_le_pi]
    unfold rate
    calc _ = c * n * |θ| * (1 + Real.log n / 2) := by ring
      _ ≤ c * n * |θ| * (1 + Real.log (Real.pi / |θ|)) := by gcongr
      _ = _ := by ring
  · refine le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc.le
    have h1 : |θ| ≤ rate θ := by unfold rate; nlinarith
    calc Real.sqrt n ≤ Real.sqrt n * (|θ| * Real.sqrt n) := le_mul_of_one_le_right hs.le h.le
      _ = n * |θ| := by linear_combination |θ| * hss
      _ ≤ _ := by gcongr

lemma log_succ_le {n : ℕ} (hn : 1 ≤ n) : Real.log (n + 1) ≤ 2 * (1 + Real.log n / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : Real.log (n + 1) ≤ Real.log (2 * n) := Real.log_le_log (by linarith) (by linarith)
  rw [Real.log_mul (by norm_num) (by linarith)] at h1
  have := Real.log_two_lt_d9
  linarith

lemma sqrt_exp_le {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(c * Real.sqrt n)) ≤ 24 / c ^ 4 / (n * Real.log (n + 1)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
  have hl2 : Real.log ((n : ℝ) + 1) ≤ n := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < n + 1); linarith
  have h1 := Real.pow_div_factorial_le_exp (c * Real.sqrt n) (by positivity) 4
  have e : (c * Real.sqrt n) ^ 4 = c ^ 4 * (n : ℝ) ^ 2 := by
    have := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n)
    calc _ = c ^ 4 * (Real.sqrt n ^ 2) ^ 2 := by ring
      _ = _ := by rw [this]
  rw [e] at h1
  rw [Real.exp_neg, div_div]
  refine (inv_anti₀ (by positivity) h1).trans ?_
  rw [inv_div]
  norm_num [Nat.factorial]
  gcongr
  nlinarith

/-- Mass of a point for one coordinate. -/
theorem local_word {w : ℤ → ℝ} (h : LogTail w) : ∃ C : ℝ, 0 < C ∧ ∀ (a : F14.Side) (n : ℕ), 1 ≤ n →
    ∀ x : ℤ, (wordLaw w n {v | ∑ i, P34.sideStep a (v i) = x}).toReal ≤
      C / (n * Real.log (n + 1)) := by
  obtain ⟨c, hc, H⟩ := h.symb_decay
  refine ⟨4 / c + 2 * Real.pi * (24 / c ^ 4), by positivity, fun a n hn x => ?_⟩
  have hP := h.isProbabilityMeasure_word n
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl : 0 < Real.log (n + 1) := Real.log_pos (by linarith)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  let S : (Fin n → S08.RawMove) → ℤ := fun v => ∑ i, P34.sideStep a (v i)
  have hchar (θ : ℝ) : ∫ v, ph (θ * S v) ∂wordLaw w n = (1 / 2 + symb w θ) ^ n := by
    have hS (v : Fin n → S08.RawMove) : ((S v : ℤ) : ℝ) = match a with
        | .left => ((S12.integerEndpoint v).1 : ℝ) | .right => ((S12.integerEndpoint v).2 : ℝ) := by
      cases a
      · change _ = ((S12.integerEndpoint v).1 : ℝ)
        rw [integerEndpoint_fst]; simp only [S]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases v i with ⟨_ | _, d⟩ <;> simp [S08.rawVector, P34.sideStep]
      · change _ = ((S12.integerEndpoint v).2 : ℝ)
        rw [integerEndpoint_snd]; simp only [S]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases v i with ⟨_ | _, d⟩ <;> simp [S08.rawVector, P34.sideStep]
    simp_rw [hS]
    cases a
    · have := h.char_word n (θ, 0)
      simp only [zero_mul, add_zero, h.symb_zero] at this
      rw [add_comm]; exact this
    · have := h.char_word n (0, θ)
      simp only [zero_mul, zero_add, h.symb_zero] at this
      exact this
  have hinv := inversion_one (wordLaw w n) (S := S) (measurable_of_countable _) x
  simp_rw [hchar] at hinv
  have hnorm := congrArg norm hinv
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg] at hnorm
  change (wordLaw w n {v | S v = x}).toReal ≤ _
  rw [hnorm, norm_mul]
  let l : ℝ := 1 + Real.log n / 2
  have hl1 : 0 < l := by simp only [l]; linarith
  obtain ⟨i1, i2⟩ := integral_exp_abs (b := c * n * l) (by positivity)
  let g : ℝ → ℝ := fun θ => Real.exp (-(c * n * l * |θ|)) + Real.exp (-(c * Real.sqrt n))
  have hfin : IsFiniteMeasure (volume.restrict torus) := by unfold torus; infer_instance
  have hg : IntegrableOn g torus := i1.integrableOn.add (integrable_const _)
  have b1 : ‖∫ θ in torus, (1 / 2 + symb w θ) ^ n * ph (-(θ * x))‖ ≤ ∫ θ in torus, g θ := by
    refine norm_integral_le_of_norm_le hg ?_
    refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun θ hθ => ?_)
    have hθ' : |θ| ≤ Real.pi := abs_le.2 hθ
    rw [norm_mul, norm_ph, mul_one, norm_pow]
    refine le_trans ?_ (rate_split hc hn hθ')
    have h1 : ‖(1 / 2 : ℂ) + symb w θ‖ ≤ Real.exp (-(c * rate θ)) := by
      refine (norm_add_le _ _).trans ?_
      have h2 := H θ hθ'
      have h3 := Real.add_one_le_exp (-(c * rate θ))
      have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [h4]; linarith
    calc _ ≤ Real.exp (-(c * rate θ)) ^ n := pow_le_pow_left₀ (norm_nonneg _) h1 n
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have b2 : ∫ θ in torus, g θ ≤ 2 / (c * n * l) + 2 * Real.pi * Real.exp (-(c * Real.sqrt n)) := by
    simp only [g]
    rw [integral_add i1.integrableOn (integrable_const _)]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← i2]
      exact setIntegral_le_integral i1 (ae_of_all _ fun _ => (Real.exp_pos _).le)
    · rw [setIntegral_const, torus, Real.volume_real_Icc_of_le (by linarith [Real.pi_pos]), smul_eq_mul]
      ring
  have b3 : 2 / (c * n * l) ≤ 4 / c / (n * Real.log (n + 1)) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := log_succ_le hn
    have h5 : 0 < c * (n : ℝ) := by positivity
    calc _ = 2 * (c * n) * Real.log (n + 1) := by ring
      _ ≤ 2 * (c * n) * (2 * l) := by gcongr
      _ = _ := by ring
  have b4 := mul_le_mul_of_nonneg_left (sqrt_exp_le hc hn) (by positivity : 0 ≤ 2 * Real.pi)
  calc _ ≤ 1 * ∫ θ in torus, g θ := mul_le_mul inv_two_pi_le b1 (norm_nonneg _) zero_le_one
    _ ≤ 4 / c / (n * Real.log (n + 1)) +
        2 * Real.pi * (24 / c ^ 4 / (n * Real.log (n + 1))) := by linarith
    _ = _ := by ring

end CriticalFK.P264
