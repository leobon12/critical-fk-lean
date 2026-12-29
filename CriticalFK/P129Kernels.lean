import CriticalFK.P129Power
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! P129. The two expansions which are used: `log |z - w̄|` on a ball away from the real line, and
`log |(e^z - e^w) / (z - w)|` on a ball of radius `19/10` with real centre. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P129
variable {V : Window}

theorem hasExpn_logbar {H ρ : ℝ} (hρ : 0 < ρ) (hH : ρ < H) (hV : points V ⊆ Metric.ball ((H : ℂ) * Complex.I) ρ)
    (hV0 : ∀ z ∈ points V, 0 < z.im) : HasExpn V fun z w => Real.log ‖z - star w‖ := by
  have hH0 : 0 < H := hρ.trans hH
  set d : ℂ := 2 * H * Complex.I with hd
  have hdn : ‖d‖ = 2 * H := by simp [hd, abs_of_pos hH0]
  have hd0 : d ≠ 0 := norm_ne_zero_iff.1 (by rw [hdn]; positivity)
  set φ : ℂ → ℂ := fun z => (z - H * Complex.I) / d
  set ψ : ℂ → ℂ := fun w => -(star (w - H * Complex.I)) / d
  have hn : ∀ z ∈ points V, ‖z - H * Complex.I‖ ≤ ρ := fun z hz => (mem_ball_iff_norm.1 (hV hz)).le
  have e : ∀ z w : ℂ, z - star w = d * (1 + (φ z + ψ w)) := fun z w => by
    have h1 : star (w - H * Complex.I) = star w + H * Complex.I := by simp
    simp only [φ, ψ, h1]
    field_simp
    simp only [hd]; ring
  have hne : ∀ z ∈ points V, ∀ w ∈ points V, z - star w ≠ 0 := fun z hz w hw h => by
    have := congrArg Complex.im h
    simp at this
    linarith [hV0 z hz, hV0 w hw]
  have el : ∀ z ∈ points V, ∀ w ∈ points V,
      (Complex.log (1 + (φ z + ψ w))).re = Real.log ‖z - star w‖ - Real.log (2 * H) := fun z hz w hw => by
    have h1 := hne z hz w hw
    rw [e z w] at h1 ⊢
    rw [Complex.log_re, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hd0) (norm_ne_zero_iff.2 (right_ne_zero_of_mul h1)), hdn]
    ring
  have h := hasExpn_series (V := V) (c := fun n => (-1) ^ (n + 1) / n) (F := fun u => Complex.log (1 + u))
    (φ := φ) (ψ := ψ) (M := 1) (r := 1) (ρ := ρ / (2 * H)) (by positivity)
    (by rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith) (fun n => ?_) (fun u hu => ?_)
    ((continuousOn_id.sub continuousOn_const).div_const _)
    (((continuous_star.comp (continuous_id.sub continuous_const)).neg.div_const _).continuousOn)
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz w hw => ?_)
  · refine (h.add (hasExpn_const (Real.log (2 * H)))).congr fun z hz w hw => ?_
    simp only [el z hz w hw]; ring
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_pow, div_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (by exact_mod_cast hn)).2 (by exact_mod_cast hn)
  · have : ‖u‖ < 1 := lt_of_le_of_lt hu (by rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith)
    exact (Complex.hasSum_taylorSeries_log this).congr_fun fun n => by ring
  · simp only [φ]
    rw [norm_div, hdn]
    exact div_le_div_of_nonneg_right (hn z hz) (by positivity)
  · simp only [ψ]
    rw [norm_div, hdn, norm_neg, norm_star]
    exact div_le_div_of_nonneg_right (hn z hz) (by positivity)
  · simp only [el z hz w hw, el w hw z hz]
    rw [show w - star z = -star (z - star w) by simp, norm_neg, norm_star]

/-- `2 sinh (u/2)` divided by `u`. -/
def shc (u : ℂ) : ℂ := dslope (fun v : ℂ => 2 * Complex.sinh (v / 2)) 0 u

theorem shc_mul (u : ℂ) : u * shc u = 2 * Complex.sinh (u / 2) := by
  have := sub_smul_dslope (fun v : ℂ => 2 * Complex.sinh (v / 2)) 0 u
  simpa [shc] using this

theorem shc_diff : Differentiable ℂ shc := by
  have h : DifferentiableOn ℂ (fun v : ℂ => 2 * Complex.sinh (v / 2)) univ := by
    have : Differentiable ℂ fun v : ℂ => 2 * Complex.sinh (v / 2) := by fun_prop
    exact this.differentiableOn
  exact differentiableOn_univ.1 ((Complex.differentiableOn_dslope univ_mem).2 h)

theorem shc_zero : shc 0 = 1 := by
  have h : HasDerivAt (fun v : ℂ => 2 * Complex.sinh (v / 2)) 1 0 := by
    have h1 := (((hasDerivAt_id (0 : ℂ)).div_const 2).csinh).const_mul 2
    simpa using h1
  rw [shc, dslope_same, h.deriv]

/-- The tail of the series of `sinh`. -/
theorem sinh_sub_le {v : ℂ} (hv : ‖v‖ ≤ 2) : ‖Complex.sinh v - v‖ ≤ ‖v‖ * (9 / 10) := by
  have h1 := Complex.hasSum_sinh v
  have h2 := Real.hasSum_sinh 2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  simp only [Finset.sum_range_one, mul_zero, zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h1 h2
  have h0 : ∀ n : ℕ, ‖v ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℂ)‖ ≤
      ‖v‖ / 2 * (2 ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)) := fun n => by
    rw [norm_div, norm_pow, Complex.norm_natCast, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [pow_succ, pow_succ (2 : ℝ), mul_comm]
    have := pow_le_pow_left₀ (norm_nonneg v) hv (2 * (n + 1))
    nlinarith [norm_nonneg v]
  have h3 := tsum_of_norm_bounded (h2.mul_left (‖v‖ / 2)) h0
  rw [h1.tsum_eq] at h3
  refine h3.trans ?_
  have h4 : Real.sinh 2 ≤ 3.75 := by
    rw [Real.sinh_eq]
    have h5 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h6 := Real.exp_one_lt_d9
    have h7 := Real.exp_pos 1
    have h8 := Real.exp_pos (-2)
    nlinarith
  nlinarith [norm_nonneg v]

theorem shc_near {u : ℂ} (hu : ‖u‖ ≤ 4) : ‖shc u - 1‖ ≤ 9 / 10 := by
  rcases eq_or_ne u 0 with rfl | h0
  · rw [shc_zero]; norm_num
  have h1 : u * (shc u - 1) = 2 * (Complex.sinh (u / 2) - u / 2) := by rw [mul_sub, shc_mul]; ring
  have h2 := sinh_sub_le (v := u / 2) (by rw [norm_div]; norm_num; linarith)
  have h3 := congrArg norm h1
  rw [norm_mul, norm_mul] at h3
  have h4 : ‖u / 2‖ = ‖u‖ / 2 := by rw [norm_div]; norm_num
  rw [h4] at h2
  have h5 : 0 < ‖u‖ := norm_pos_iff.2 h0
  have h6 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [h6] at h3
  refine le_of_mul_le_mul_left (a := ‖u‖) ?_ h5
  rw [h3]; linarith

theorem shc_slit {u : ℂ} (hu : ‖u‖ ≤ 4) : shc u ∈ Complex.slitPlane := by
  have h := (Complex.abs_re_le_norm _).trans (shc_near hu)
  have h1 := (abs_le.1 h).1
  simp at h1
  exact Or.inl (by linarith)

theorem shc_ne {u : ℂ} (hu : ‖u‖ ≤ 4) : shc u ≠ 0 := Complex.slitPlane_ne_zero (shc_slit hu)

/-- The logarithm of `shc` as a power series. -/
theorem shc_series : ∃ (c : ℕ → ℂ) (M : ℝ), (∀ n, ‖c n‖ ≤ M / (39 / 10 : ℝ) ^ n) ∧
    ∀ u : ℂ, ‖u‖ ≤ 2 * (19 / 10) → HasSum (fun n => c n * u ^ n) (Complex.log (shc u)) := by
  have hd : DifferentiableOn ℂ (fun u => Complex.log (shc u)) (Metric.ball 0 4) := fun u hu =>
    ((shc_diff u).clog (shc_slit (by simpa using (mem_ball_zero_iff.1 hu).le))).differentiableWithinAt
  have hsub : Metric.closedBall (0 : ℂ) (39 / 10) ⊆ Metric.ball 0 4 := Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (39 / 10)).exists_bound_of_continuousOn (hd.mono hsub).continuousOn
  refine ⟨fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun u => Complex.log (shc u)) 0, M, fun n => ?_, fun u hu => ?_⟩
  · have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (C := M) n (by norm_num : (0 : ℝ) < 39 / 10)
      ((hd.mono hsub).diffContOnCl_ball subset_rfl) fun z hz => hM z (Metric.sphere_subset_closedBall hz)
    rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by positivity), ← mul_div_assoc]
    exact h
  · have h := Complex.hasSum_taylorSeries_on_ball hd (z := u) (by rw [mem_ball_zero_iff]; linarith)
    refine h.congr_fun fun n => ?_
    simp only [sub_zero, smul_eq_mul]; ring

theorem hasExpn_shc {x : ℝ} (hV : points V ⊆ Metric.ball (x : ℂ) (19 / 10)) :
    (HasExpn V fun z w => Real.log ‖shc (z - w)‖) ∧ HasExpn V fun z w => Real.log ‖shc (z - star w)‖ := by
  obtain ⟨c, M, hc, hF⟩ := shc_series
  have hn : ∀ z ∈ points V, ‖z - x‖ ≤ 19 / 10 := fun z hz => (mem_ball_iff_norm.1 (hV hz)).le
  have hneg : ∀ u, shc (-u) = shc u := fun u => by
    rcases eq_or_ne u 0 with rfl | h
    · simp
    · have h1 := shc_mul u
      have h2 := shc_mul (-u)
      rw [neg_div, Complex.sinh_neg] at h2
      exact mul_left_cancel₀ h (by linear_combination -h1 - h2)
  have hst : ∀ u, shc (star u) = star (shc u) := fun u => by
    rcases eq_or_ne u 0 with rfl | h
    · simp [shc_zero]
    · have h1 := congrArg star (shc_mul u)
      have h2 := shc_mul (star u)
      have h3 : star (2 * Complex.sinh (u / 2)) = 2 * Complex.sinh (star u / 2) := by
        have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
        simp [← Complex.sinh_conj, c2]
      rw [h3, star_mul, ← h2, mul_comm] at h1
      exact (mul_left_cancel₀ (star_ne_zero.2 h) h1).symm
  constructor
  · refine (hasExpn_series (V := V) (φ := fun z => z - x) (ψ := fun w => -(w - x)) (by norm_num) (by norm_num) hc hF
      (continuousOn_id.sub continuousOn_const) (continuousOn_id.sub continuousOn_const).neg hn
      (fun z hz => by rw [norm_neg]; exact hn z hz) (fun z hz w hw => ?_)).congr fun z hz w hw => ?_
    · rw [Complex.log_re, Complex.log_re, show w - (x : ℂ) + -(z - x) = -(z - x + -(w - x)) by ring, hneg]
    · rw [Complex.log_re]; congr 3; ring
  · have hx : star (x : ℂ) = x := Complex.conj_ofReal x
    refine (hasExpn_series (V := V) (φ := fun z => z - x) (ψ := fun w => -star (w - x)) (by norm_num) (by norm_num) hc hF
      (continuousOn_id.sub continuousOn_const)
      (continuous_star.comp (continuous_id.sub continuous_const)).neg.continuousOn hn
      (fun z hz => by rw [norm_neg, norm_star]; exact hn z hz) (fun z hz w hw => ?_)).congr fun z hz w hw => ?_
    · rw [Complex.log_re, Complex.log_re,
        show w - (x : ℂ) + -star (z - (x : ℂ)) = -star (z - x + -star (w - x)) by simp, hneg, hst, norm_star]
    · rw [Complex.log_re, star_sub, hx]; congr 3; ring

/-- The kernel in the exponential chart. -/
theorem log_exp_sub {z w : ℂ} (hzw : z ≠ w) (hn : ‖z - w‖ ≤ 4) :
    Real.log ‖Complex.exp z - Complex.exp w‖ = z.re / 2 + w.re / 2 + Real.log ‖z - w‖ + Real.log ‖shc (z - w)‖ := by
  have e : Complex.exp z - Complex.exp w = Complex.exp ((z + w) / 2) * ((z - w) * shc (z - w)) := by
    rw [shc_mul, Complex.sinh, mul_div_cancel₀ _ (two_ne_zero), mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> ring
  have h1 : ‖z - w‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hzw)
  have h2 : ‖shc (z - w)‖ ≠ 0 := norm_ne_zero_iff.2 (shc_ne hn)
  rw [e, norm_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)) (mul_ne_zero h1 h2),
    Real.log_mul h1 h2, Complex.norm_exp, Real.log_exp]
  simp; ring

end CriticalFK.P129
