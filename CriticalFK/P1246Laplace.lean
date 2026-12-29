import CriticalFK.P25Gauss

/-! P1246: the end of the annulus estimate, without geometry. If exponential moments of
`N n + R - s D n / 2` are at least one, `N n` is small and `D n` tends to infinity on `F`, then `F` is null. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1246

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]

/-- The exponential as an extended nonnegative number. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

theorem measurable_ex : Measurable ex := ENNReal.measurable_ofReal.comp Real.measurable_exp

theorem ex_mono {x y : ℝ} (h : x ≤ y) : ex x ≤ ex y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)

theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

theorem continuous_ex : Continuous ex := ENNReal.continuous_ofReal.comp Real.continuous_exp

theorem two_ex (x y : ℝ) : 2 * ex (x + y) ≤ ex (2 * x) + ex (2 * y) := by
  have h : 2 * Real.exp (x + y) ≤ Real.exp (2 * x) + Real.exp (2 * y) := by
    rw [Real.exp_add, two_mul x, two_mul y, Real.exp_add, Real.exp_add]
    nlinarith [sq_nonneg (Real.exp x - Real.exp y)]
  unfold ex
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal h

theorem ex_le (s x : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : ex (s * x) ≤ ex x + 1 := by
  rcases le_total 0 x with h | h
  · exact (ex_mono (by nlinarith)).trans le_self_add
  · exact ((ex_mono (mul_nonpos_of_nonneg_of_nonpos h0 h)).trans ex_zero.le).trans le_add_self

theorem laplace_end {N D : ℕ → Ω → ℝ} {R : Ω → ℝ}
    (hD : ∀ n, Measurable (D n)) (hR : Measurable R) (h0 : ∀ n, ∀ᵐ ω ∂Q, 0 ≤ D n ω)
    (h1 : ∀ n, ∀ s : ℝ, 0 < s → 1 ≤ ∫⁻ ω, ex (s * (N n ω + R ω) - s ^ 2 * D n ω / 2) ∂Q)
    (h2 : ∀ s : ℝ, 0 < s → ∃ b : ℕ → ℝ≥0∞, Tendsto b atTop (𝓝 1) ∧
      ∀ n, ∫⁻ ω, ex (2 * (s * N n ω)) ∂Q ≤ b n)
    (h3 : ∫⁻ ω, ex (2 * R ω) ∂Q ≠ ∞) {F : Set Ω} (hF : MeasurableSet F)
    (hl : ∀ᵐ ω ∂Q, ω ∈ F → Tendsto (fun n => D n ω) atTop atTop) : Q F = 0 := by
  have hdom : ∫⁻ ω, (ex (2 * R ω) + 1) ∂Q ≠ ∞ := by
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    exact ENNReal.add_ne_top.2 ⟨h3, ENNReal.one_ne_top⟩
  have key : ∀ s : ℝ, 0 < s → s ≤ 1 → 2 ≤ 1 + ∫⁻ ω in Fᶜ, ex (s * (2 * R ω)) ∂Q := by
    intro s hs hs1
    obtain ⟨b, hb, hbn⟩ := h2 s hs
    let Y : ℕ → Ω → ℝ≥0∞ := fun n ω => ex (2 * (s * R ω - s ^ 2 * D n ω / 2))
    have mY : ∀ n, Measurable (Y n) := fun n => measurable_ex.comp (by fun_prop)
    have hY : ∀ n, ∀ᵐ ω ∂Q, Y n ω ≤ ex (s * (2 * R ω)) := fun n => by
      filter_upwards [h0 n] with ω h
      exact ex_mono (by nlinarith [mul_nonneg (sq_nonneg s) h])
    have t : Tendsto (fun n => ∫⁻ ω, F.indicator (Y n) ω ∂Q) atTop (𝓝 (∫⁻ _, 0 ∂Q)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun ω => ex (2 * R ω) + 1)
        (fun n => (mY n).indicator hF) (fun n => ?_) hdom ?_
      · filter_upwards [hY n] with ω h
        exact (indicator_le_self _ _ _).trans (h.trans (ex_le _ _ hs.le hs1))
      · filter_upwards [hl] with ω h
        by_cases hω : ω ∈ F
        · simp only [indicator_of_mem hω]
          have h5 : Tendsto (fun n => 2 * (s * R ω - s ^ 2 * D n ω / 2)) atTop atBot := by
            have h6 := tendsto_atBot_add_const_left atTop (2 * (s * R ω))
              (tendsto_neg_atTop_atBot.comp ((h hω).const_mul_atTop (pow_pos hs 2)))
            refine h6.congr fun n => ?_
            simp only [Function.comp]; ring
          have h7 := ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp h5)
          rw [ENNReal.ofReal_zero] at h7
          exact h7
        · simp only [indicator_of_notMem hω]
          exact tendsto_const_nhds
    rw [lintegral_zero] at t
    have h4 : ∀ n, 2 ≤ b n + (∫⁻ ω in Fᶜ, ex (s * (2 * R ω)) ∂Q +
        ∫⁻ ω, F.indicator (Y n) ω ∂Q) := by
      intro n
      calc (2 : ℝ≥0∞) = 2 * 1 := (mul_one _).symm
        _ ≤ 2 * ∫⁻ ω, ex (s * (N n ω + R ω) - s ^ 2 * D n ω / 2) ∂Q := by gcongr; exact h1 n s hs
        _ = ∫⁻ ω, 2 * ex (s * (N n ω + R ω) - s ^ 2 * D n ω / 2) ∂Q :=
          (lintegral_const_mul' _ _ (by norm_num)).symm
        _ ≤ ∫⁻ ω, (ex (2 * (s * N n ω)) + Y n ω) ∂Q := by
          refine lintegral_mono fun ω => ?_
          have := two_ex (s * N n ω) (s * R ω - s ^ 2 * D n ω / 2)
          rwa [show s * N n ω + (s * R ω - s ^ 2 * D n ω / 2) =
            s * (N n ω + R ω) - s ^ 2 * D n ω / 2 by ring] at this
        _ = ∫⁻ ω, ex (2 * (s * N n ω)) ∂Q + ∫⁻ ω, Y n ω ∂Q := lintegral_add_right _ (mY n)
        _ ≤ _ := by
          refine add_le_add (hbn n) ?_
          rw [← lintegral_add_compl (Y n) hF, add_comm, lintegral_indicator hF]
          exact add_le_add (lintegral_mono_ae (ae_restrict_of_ae (hY n))) le_rfl
    have h5 := hb.add (tendsto_const_nhds (x := ∫⁻ ω in Fᶜ, ex (s * (2 * R ω)) ∂Q) |>.add t)
    rw [add_zero] at h5
    exact ge_of_tendsto' h5 h4
  have hs : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have t2 : Tendsto (fun k : ℕ => ∫⁻ ω in Fᶜ, ex (1 / ((k : ℝ) + 1) * (2 * R ω)) ∂Q) atTop
      (𝓝 (∫⁻ _ in Fᶜ, 1 ∂Q)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun ω => ex (2 * R ω) + 1)
      (fun k => measurable_ex.comp (by fun_prop)) (fun k => ae_of_all _ fun ω => ?_)
      (ne_top_of_le_ne_top hdom (setLIntegral_le_lintegral _ _)) (ae_of_all _ fun ω => ?_)
    · refine ex_le _ _ (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    · have h7 := hs.mul_const (2 * R ω)
      rw [zero_mul] at h7
      have h := (continuous_ex.tendsto 0).comp h7
      rwa [ex_zero] at h
  have h6 : (2 : ℝ≥0∞) ≤ 1 + Q Fᶜ := by
    have h7 := ge_of_tendsto' (tendsto_const_nhds (x := (1 : ℝ≥0∞)) |>.add t2) fun k : ℕ =>
      key (1 / ((k : ℝ) + 1)) (by positivity) (by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
    rwa [setLIntegral_const, one_mul] at h7
  have h8 : Q Fᶜ = 1 := by
    refine le_antisymm prob_le_one ?_
    have : (1 : ℝ≥0∞) + 1 ≤ 1 + Q Fᶜ := by rwa [one_add_one_eq_two]
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 this
  rwa [prob_compl_eq_one_iff hF] at h8

end CriticalFK.P1246
