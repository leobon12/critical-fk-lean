import CriticalFK.P33Symbol

/-! The bound `‖symb w θ‖ ≤ 1/2 - c s(θ)` on the whole torus. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

/-- The logarithmic rate `|θ| (1 + log(π/|θ|))`; zero at `θ = 0`. -/
def rate (θ : ℝ) : ℝ := |θ| * (1 + Real.log (Real.pi / |θ|))

lemma rate_nonneg {θ : ℝ} (h : |θ| ≤ Real.pi) : 0 ≤ rate θ := by
  unfold rate
  rcases (abs_nonneg θ).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · have : 0 ≤ Real.log (Real.pi / |θ|) := Real.log_nonneg (by rwa [le_div_iff₀ h0, one_mul])
    positivity

lemma rate_le_pi {θ : ℝ} : rate θ ≤ Real.pi := by
  unfold rate
  rcases (abs_nonneg θ).eq_or_lt with h0 | h0
  · rw [← h0]; simp [Real.pi_pos.le]
  · have := Real.log_le_sub_one_of_pos (div_pos Real.pi_pos h0)
    calc _ ≤ |θ| * (Real.pi / |θ|) := by gcongr; linarith
      _ = Real.pi := by field_simp

lemma symb_neg (θ : ℝ) : symb w (-θ) = (starRingEnd ℂ) (symb w θ) := by
  unfold symb
  rw [Complex.conj_tsum]
  refine tsum_congr fun d => ?_
  rw [map_mul, Complex.conj_ofReal]
  congr 1
  unfold ph
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring

lemma norm_symb_abs (θ : ℝ) : ‖symb w |θ|‖ = ‖symb w θ‖ := by
  rcases abs_choice θ with h | h <;> rw [h]
  rw [symb_neg, Complex.norm_conj]

lemma LogTail.continuous_symb (h : LogTail w) : Continuous (symb w) := by
  unfold symb
  refine continuous_tsum (u := w) (fun d => ?_) h.total.summable
    (fun d θ => by simp [abs_of_nonneg (h.nonneg d)])
  exact continuous_const.mul (continuous_ph.comp (continuous_id.mul continuous_const))

lemma LogTail.symb_zero (h : LogTail w) : symb w 0 = 1 / 2 := by
  unfold symb; simpa using h.hasSum_ofReal.tsum_eq

/-- Large consecutive atoms are positive: no period. -/
lemma LogTail.exists_consecutive (h : LogTail w) : ∃ d : ℤ, 0 < w d ∧ 0 < w (d + 1) := by
  obtain ⟨N, hN⟩ := tail_close h.right (η := 1 / (2 * Real.pi ^ 2)) (by positivity)
  have hp : ∀ k ≥ max N 2, 0 < w (k : ℕ) := by
    intro k hk
    have h1 := (abs_le.1 (hN k (le_of_max_le_left hk))).1
    have h2 := ell_pos (le_of_max_le_right hk)
    have h3 : 0 < ell k / Real.pi ^ 2 := by positivity
    have h4 : 1 / (2 * Real.pi ^ 2) * ell k = ell k / Real.pi ^ 2 / 2 := by field_simp
    linarith
  exact ⟨(max N 2 : ℕ), hp _ le_rfl, by exact_mod_cast hp (max N 2 + 1) (Nat.le_succ _)⟩

lemma ph_eq_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) : ph θ ≠ 1 := by
  intro h
  have := congrArg Complex.re h
  rw [re_ph, Complex.one_re] at this
  have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
  rw [Real.cos_zero] at h2; linarith

lemma LogTail.norm_symb_lt (h : LogTail w) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ Real.pi) :
    ‖symb w θ‖ < 1 / 2 := by
  obtain ⟨d, hd, hd'⟩ := h.exists_consecutive
  have hs := h.summable_symb θ
  have hne : d ≠ d + 1 := by omega
  have e1 := hs.sum_add_tsum_compl (s := {d, d + 1})
  have e2 := h.total.summable.sum_add_tsum_compl (s := {d, d + 1})
  rw [Finset.sum_pair hne] at e1 e2
  rw [h.total.tsum_eq] at e2
  have h3 : ‖∑' x : ((({d, d + 1} : Finset ℤ) : Set ℤ)ᶜ : Set ℤ), (w x : ℂ) * ph (θ * (x : ℤ))‖ ≤
      ∑' x : ((({d, d + 1} : Finset ℤ) : Set ℤ)ᶜ : Set ℤ), w x := by
    refine tsum_of_norm_bounded (h.total.summable.subtype _).hasSum fun x => ?_
    simp [abs_of_nonneg (h.nonneg x)]
  have h4 : ‖(w d : ℂ) * ph (θ * d) + (w (d + 1) : ℂ) * ph (θ * (d + 1 : ℤ))‖ < w d + w (d + 1) := by
    have e : (w d : ℂ) * ph (θ * d) + (w (d + 1) : ℂ) * ph (θ * (d + 1 : ℤ)) =
        ph (θ * d) * ((w d : ℂ) + w (d + 1) * ph θ) := by
      push_cast; rw [mul_add θ, mul_one, ph_add]; ring
    rw [e, norm_mul, norm_ph, one_mul]
    have hsq : ‖(w d : ℂ) + w (d + 1) * ph θ‖ ^ 2 < (w d + w (d + 1)) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, re_ph, im_ph, zero_add]
      have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
      rw [Real.cos_zero] at h2
      have e4 : (w d + w (d + 1) * Real.cos θ) * (w d + w (d + 1) * Real.cos θ) +
          w (d + 1) * Real.sin θ * (w (d + 1) * Real.sin θ) =
          (w d + w (d + 1)) ^ 2 - 2 * (w d * w (d + 1) * (1 - Real.cos θ)) := by
        linear_combination w (d + 1) ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [e4]
      linarith [mul_pos (mul_pos hd hd') (sub_pos.2 h2)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  unfold symb
  rw [← e1]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- The decay bound on the whole torus. -/
theorem LogTail.symb_decay (h : LogTail w) :
    ∃ c : ℝ, 0 < c ∧ ∀ θ, |θ| ≤ Real.pi → ‖symb w θ‖ ≤ 1 / 2 - c * rate θ := by
  have hpi := Real.pi_pos
  obtain ⟨θ₁, h1, H1⟩ := h.defect_re (η := 1 / (4 * Real.pi)) (by positivity)
  obtain ⟨θ₂, h2, H2⟩ := h.defect_im (η := 1 / (4 * Real.pi)) (by positivity)
  obtain ⟨θ₃, h3, H3⟩ := Metric.continuous_iff.1 (Complex.continuous_re.comp h.continuous_symb)
    0 (1 / 2) (by norm_num)
  let δ := min (min θ₁ θ₂) (min (min (Real.exp (-3)) (θ₃ / 2)) Real.pi)
  have hδ : 0 < δ := by positivity
  obtain ⟨θm, hm, hmax⟩ := (isCompact_Icc (a := δ) (b := Real.pi)).exists_isMaxOn
    ⟨Real.pi, (min_le_right _ _).trans (min_le_right _ _), le_rfl⟩
    h.continuous_symb.norm.continuousOn
  have hρ := h.norm_symb_lt (hδ.trans_le hm.1) hm.2
  set ρ := ‖symb w θm‖
  refine ⟨min (1 / (8 * Real.pi)) ((1 / 2 - ρ) / Real.pi),
    lt_min (by positivity) (div_pos (by linarith) hpi), fun θ hθ => ?_⟩
  have hr := rate_nonneg hθ
  rw [← norm_symb_abs, show rate θ = rate |θ| by simp [rate]] at *
  rcases (abs_nonneg θ).eq_or_lt with h0 | h0
  · rw [← h0, h.symb_zero]; simp [rate]
  set x := |θ|
  rcases le_total x δ with hx | hx
  · have a1 := (abs_le.1 (H1 x h0 (hx.trans ((min_le_left _ _).trans (min_le_left _ _)))))
    have a2 := H2 x h0 (hx.trans ((min_le_left _ _).trans (min_le_right _ _)))
    set L := x * Real.log (1 / x)
    have hl : 3 ≤ Real.log (1 / x) := by
      rw [one_div, Real.log_inv]
      have := Real.log_le_log h0 (hx.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
      rw [Real.log_exp] at this; linarith
    have hrate : rate x ≤ 2 * L := by
      unfold rate
      rw [abs_of_pos h0, Real.log_div hpi.ne' h0.ne']
      have : Real.log Real.pi ≤ 2 := by
        have h4 : Real.log Real.pi ≤ Real.log 4 := Real.log_le_log hpi Real.pi_le_four
        have h5 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_lt_d9]
      have h6 : Real.log (1 / x) = - Real.log x := by rw [one_div, Real.log_inv]
      simp only [L]
      rw [h6] at hl ⊢
      nlinarith
    -- the norm is at most `|1/2 - Re| + |Im|`
    have e1 : (1 / 2 - symb w x).re = 1 / 2 - (symb w x).re := by simp
    have e2 : (1 / 2 - symb w x).im = -(symb w x).im := by simp
    rw [e1] at a1; rw [e2, abs_neg] at a2
    have hnn : 0 ≤ (symb w x).re := by
      have hx3 : x ≤ θ₃ / 2 := hx.trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (min_le_right _ _)))
      have := H3 x (by rw [Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
      rw [Real.dist_eq] at this
      simp only [Function.comp_apply, h.symb_zero] at this
      have h4 := (abs_lt.1 this).1
      norm_num at h4; exact h4.le
    have h7 := Complex.norm_le_abs_re_add_abs_im (symb w x)
    rw [abs_of_nonneg hnn] at h7
    have h8 : 1 / Real.pi * L - 1 / (4 * Real.pi) * L - 1 / (4 * Real.pi) * L =
        1 / (4 * Real.pi) * (2 * L) := by field_simp; ring
    have h9 : min (1 / (8 * Real.pi)) ((1 / 2 - ρ) / Real.pi) * rate x ≤ 1 / (4 * Real.pi) * (2 * L) := by
      apply mul_le_mul ((min_le_left _ _).trans _) hrate hr (by positivity)
      apply one_div_le_one_div_of_le (by positivity); linarith
    linarith [a1.1]
  · have a1 : ‖symb w x‖ ≤ ρ := hmax ⟨hx, hθ⟩
    have : min (1 / (8 * Real.pi)) ((1 / 2 - ρ) / Real.pi) * rate x ≤ (1 / 2 - ρ) / Real.pi * Real.pi :=
      mul_le_mul (min_le_right _ _) rate_le_pi hr (div_nonneg (by linarith) hpi.le)
    rw [div_mul_cancel₀ _ hpi.ne'] at this
    linarith

end CriticalFK.P33
