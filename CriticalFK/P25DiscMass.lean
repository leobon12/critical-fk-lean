import CriticalFK.P25DiscRad
import CriticalFK.P25DiscArea
import Mathlib.Analysis.Real.Pi.Bounds

/-! P25: the weighted area of the disc is infinite, and the points where a univalent self-map has
large gradient carry a finite part. -/
noncomputable section
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P25.Disc

theorem mass_mono {s t : Set ℂ} (h : s ⊆ t) : mass s ≤ mass t := lintegral_mono_set h

theorem mass_step (n : ℕ) : mass (ball 0 (1 - (1 / 2) ^ n)) + ENNReal.ofReal (1 / 8) ≤
    mass (ball 0 (1 - (1 / 2) ^ (n + 1))) := by
  set a : ℝ := (1 / 2) ^ (n + 1) with ha
  have ha0 : 0 < a := by positivity
  have h2 : ((1 : ℝ) / 2) ^ n = 2 * a := by rw [ha, pow_succ]; ring
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, pow_succ]
    have : ((1 : ℝ) / 2) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  rw [h2]
  have hsub : ball (0 : ℂ) (1 - 2 * a) ⊆ ball 0 (1 - a) := ball_subset_ball (by linarith)
  have hu : ball (0 : ℂ) (1 - a) = ball 0 (1 - 2 * a) ∪ (ball 0 (1 - a) \ ball 0 (1 - 2 * a)) :=
    (union_sdiff_cancel hsub).symm
  have hm : MeasurableSet (ball (0 : ℂ) (1 - a) \ ball 0 (1 - 2 * a)) :=
    measurableSet_ball.diff measurableSet_ball
  rw [mass, mass, hu, lintegral_union hm disjoint_sdiff_right]
  gcongr
  have hlow : ENNReal.ofReal ((4 * a)⁻¹) * volume (ball (0 : ℂ) (1 - a) \ ball 0 (1 - 2 * a)) ≤
      ∫⁻ x in ball (0 : ℂ) (1 - a) \ ball 0 (1 - 2 * a), ENNReal.ofReal (wt ‖x‖) := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono' hm fun x hx => ENNReal.ofReal_le_ofReal ?_
    have h3 : ‖x‖ < 1 - a := by simpa using hx.1
    have h4 : 1 - 2 * a ≤ ‖x‖ := by simpa using hx.2
    have h5 := norm_nonneg x
    rw [wt]
    apply inv_anti₀ <;> nlinarith
  refine le_trans ?_ hlow
  rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
    Complex.volume_ball, Complex.volume_ball,
    ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_pow (by linarith),
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hπ : (1 : ℝ) ≤ NNReal.pi := by
    have := Real.pi_gt_three
    simp only [NNReal.coe_real_pi]; linarith
  have e : (4 * a)⁻¹ * ((1 - a) ^ 2 * (NNReal.pi : ℝ) - (1 - 2 * a) ^ 2 * NNReal.pi) =
      (2 - 3 * a) / 4 * NNReal.pi := by field_simp; ring
  rw [e]
  nlinarith

theorem exists_mass_ge (M : ℝ≥0∞) (hM : M ≠ ∞) : ∃ R < 1, ∀ ρ, R < ρ → M ≤ mass (ball 0 ρ) := by
  have h1 : ∀ n : ℕ, n * ENNReal.ofReal (1 / 8) ≤ mass (ball 0 (1 - (1 / 2) ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine le_trans ?_ (mass_step n)
      push_cast
      rw [add_mul, one_mul]
      gcongr
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := ENNReal.ofReal (1 / 8)) (b := M)
    (by simp) hM
  refine ⟨1 - (1 / 2) ^ n, by have : (0 : ℝ) < (1 / 2) ^ n := by positivity
                              linarith, fun ρ hρ => ?_⟩
  exact hn.le.trans ((h1 n).trans (mass_mono (ball_subset_ball hρ.le)))

/-- Large gradient has finite weighted area. -/
theorem mass_grad_le {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hi : InjOn ψ (ball 0 1)) (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {δ : ℝ} (hδ : 0 < δ) :
    mass (ball 0 1 ∩ {x | δ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)}) ≤
      ENNReal.ofReal ((δ ^ 2)⁻¹) * volume (ball (0 : ℂ) 1) := by
  have hdm : Measurable fun x => ‖deriv ψ x‖ := (measurable_deriv ψ).norm
  have hS : MeasurableSet {x : ℂ | δ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)} :=
    measurableSet_le measurable_const (hdm.mul (by fun_prop))
  calc mass _ ≤ ∫⁻ x in ball (0 : ℂ) 1 ∩ {x | δ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)},
        ENNReal.ofReal ((δ ^ 2)⁻¹) * ENNReal.ofReal (‖deriv ψ x‖ ^ 2) := by
        refine setLIntegral_mono' (measurableSet_ball.inter hS) fun x hx => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : ‖x‖ < 1 := by simpa using hx.1
        have h2 : δ ≤ ‖deriv ψ x‖ * (1 - ‖x‖ ^ 2) := hx.2
        have h0 := norm_nonneg x
        have h3 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith
        have h4 : δ ^ 2 ≤ (‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)) ^ 2 := by gcongr
        rw [wt, inv_mul_eq_div, inv_eq_one_div, div_le_div_iff₀ h3 (by positivity)]
        have h5 : (1 - ‖x‖ ^ 2) ≤ 1 := by nlinarith
        have h6 : (‖deriv ψ x‖ * (1 - ‖x‖ ^ 2)) ^ 2 ≤ ‖deriv ψ x‖ ^ 2 * (1 - ‖x‖ ^ 2) := by
          rw [mul_pow]
          have := sq_nonneg ‖deriv ψ x‖
          nlinarith [mul_nonneg this h3.le]
        linarith
    _ ≤ ∫⁻ x in ball (0 : ℂ) 1,
        ENNReal.ofReal ((δ ^ 2)⁻¹) * ENNReal.ofReal (‖deriv ψ x‖ ^ 2) :=
        lintegral_mono_set inter_subset_left
    _ ≤ _ := by
        rw [lintegral_const_mul _ (by fun_prop)]
        gcongr
        exact area_le hd hi hm

end CriticalFK.P25.Disc
