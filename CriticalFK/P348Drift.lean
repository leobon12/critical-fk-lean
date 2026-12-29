import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance

/-! P348: a centred Gaussian step lowers the mean of a square root of the distance to a target. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P348

/-- The pointwise inequality behind the drift; `Real.sqrt` is zero on negative numbers. -/
theorem sqrt_pair {u t : ℝ} (hu : 0 < u) :
    (√(u - t) + √(u + t)) / 2 ≤ √u - t ^ 2 / (8 * (u * √u)) + 2 * t ^ 4 / (u ^ 3 * √u) := by
  have hs : 0 < √u := Real.sqrt_pos.2 hu
  have hss : √u * √u = u := Real.mul_self_sqrt hu.le
  obtain ⟨s, rfl⟩ : ∃ s, t = u * s := ⟨t / u, by field_simp⟩
  have e1 : √(u - u * s) = √u * √(1 - s) := by rw [← Real.sqrt_mul hu.le]; ring_nf
  have e2 : √(u + u * s) = √u * √(1 + s) := by rw [← Real.sqrt_mul hu.le]; ring_nf
  have key : (√(1 - s) + √(1 + s)) / 2 ≤ 1 - s ^ 2 / 8 + 2 * s ^ 4 := by
    have h1 := Real.sqrt_nonneg (1 - s)
    have h2 := Real.sqrt_nonneg (1 + s)
    by_cases h : |s| ≤ 1
    · obtain ⟨h3, h4⟩ := abs_le.1 h
      have a1 := Real.sq_sqrt (show 0 ≤ 1 - s by linarith)
      have a2 := Real.sq_sqrt (show 0 ≤ 1 + s by linarith)
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      have h5 : √(1 - s) * √(1 + s) ≤ 1 - s ^ 2 / 2 := by
        rw [← Real.sqrt_mul (by linarith)]
        refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
        nlinarith [sq_nonneg (s ^ 2)]
      have h6 : ((√(1 - s) + √(1 + s)) / 2) ^ 2 ≤ (1 - s ^ 2 / 8) ^ 2 := by nlinarith [sq_nonneg (s ^ 2)]
      have h7 := (sq_le_sq₀ (by positivity) (by linarith)).1 h6
      nlinarith [sq_nonneg (s ^ 2)]
    · have h3 : 1 < |s| := not_le.1 h
      have h4 : √(1 - s) + √(1 + s) ≤ 2 * |s| := by
        have b : ∀ v : ℝ, 0 ≤ v → v ≤ 2 * |s| → √v ≤ 2 * |s| := fun v h0 hv =>
          Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
        rcases le_total 0 s with h0 | h0
        · rw [abs_of_nonneg h0] at h3 b ⊢
          rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1 - s ≤ 0), zero_add]
          exact b _ (by linarith) (by linarith)
        · rw [abs_of_nonpos h0] at h3 b ⊢
          rw [Real.sqrt_eq_zero_of_nonpos (by linarith : 1 + s ≤ 0), add_zero]
          exact b _ (by linarith) (by linarith)
      have h5 : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      have h6 : s ^ 4 = |s| ^ 4 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, h5]; ring
      rw [h5, h6]
      have h8 : |s| ^ 2 ≤ |s| ^ 4 := pow_le_pow_right₀ h3.le (by norm_num)
      nlinarith
  rw [e1, e2]
  have e3 : √u - (u * s) ^ 2 / (8 * (u * √u)) + 2 * (u * s) ^ 4 / (u ^ 3 * √u) = √u * (1 - s ^ 2 / 8 + 2 * s ^ 4) := by
    field_simp
    rw [show √u ^ 2 = u by rw [sq, hss]]
    ring
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left key hs.le]

theorem integrable_sqrt_affine (T : ℝ≥0) (u ε : ℝ) : Integrable (fun t => √(u + ε * t)) (gaussianReal 0 T) := by
  have h : Integrable (fun t : ℝ => 1 + |u| + |ε| * |t|) (gaussianReal 0 T) := by
    refine (integrable_const _).add (Integrable.const_mul ?_ _)
    exact ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  refine h.mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 := le_abs_self (u + ε * t)
  have h2 := abs_add_le u (ε * t)
  rw [abs_mul] at h2
  nlinarith [abs_nonneg u, mul_nonneg (abs_nonneg ε) (abs_nonneg t)]

/-- **The drift.** The mean root of the distance goes down by a multiple of its inverse cube. -/
theorem sqrt_drift {T : ℝ≥0} (hT : 0 < T) : ∃ c : ℝ, 1 ≤ c ∧ ∀ u : ℝ, c ≤ u →
    ∫ t, √(u - t) ∂gaussianReal 0 T ≤ √u - (T : ℝ) / 16 / (u * √u) := by
  have hT' : (0:ℝ) < T := hT
  set m := ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 T with hm
  have hm0 : 0 ≤ m := integral_nonneg fun t => by positivity
  have hi4 : Integrable (fun t : ℝ => t ^ 4) (gaussianReal 0 T) := by
    have := (memLp_id_gaussianReal (μ := 0) (v := T) 4).integrable_norm_pow (by norm_num)
    refine this.congr (ae_of_all _ fun t => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [show ((4 : ℕ)) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
  have hi2 : Integrable (fun t : ℝ => t ^ 2) (gaussianReal 0 T) := (memLp_id_gaussianReal 2).integrable_sq
  have h2 : ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 T = T := by
    have h := variance_id_gaussianReal (μ := 0) (v := T)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa using h
  refine ⟨1 + 32 * m / T, by have : 0 ≤ 32 * m / T := by positivity
                             linarith, fun u hu => ?_⟩
  have hq : 0 ≤ 32 * m / T := by positivity
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hs : 0 < √u := Real.sqrt_pos.2 hu0
  have hsym : ∫ t, √(u - t) ∂gaussianReal 0 T = ∫ t, √(u + t) ∂gaussianReal 0 T := by
    have h : (gaussianReal 0 T).map (fun t => -t) = gaussianReal 0 T := by
      rw [gaussianReal_map_neg, neg_zero]
    conv_lhs => rw [← h]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp
  have i1 : Integrable (fun t => √(u - t)) (gaussianReal 0 T) := by
    simpa [sub_eq_add_neg] using integrable_sqrt_affine T u (-1)
  have i2 : Integrable (fun t => √(u + t)) (gaussianReal 0 T) := by simpa using integrable_sqrt_affine T u 1
  have e : ∫ t, √(u - t) ∂gaussianReal 0 T = ∫ t, (√(u - t) + √(u + t)) / 2 ∂gaussianReal 0 T := by
    rw [integral_div, integral_add i1 i2, ← hsym]; ring
  rw [e]
  have i3 : Integrable (fun t : ℝ => √u - t ^ 2 / (8 * (u * √u))) (gaussianReal 0 T) :=
    (integrable_const _).sub (hi2.div_const _)
  have i4 : Integrable (fun t : ℝ => 2 * t ^ 4 / (u ^ 3 * √u)) (gaussianReal 0 T) :=
    (hi4.const_mul 2).div_const _
  refine (integral_mono ((i1.add i2).div_const 2) (i3.add i4) fun t => sqrt_pair hu0).trans ?_
  have e5 : ∫ t : ℝ, (√u - t ^ 2 / (8 * (u * √u)) + 2 * t ^ 4 / (u ^ 3 * √u)) ∂gaussianReal 0 T =
      √u - T / (8 * (u * √u)) + 2 * m / (u ^ 3 * √u) := by
    rw [integral_add i3 i4, integral_sub (integrable_const _) (hi2.div_const _), integral_div, integral_div,
      integral_const_mul, h2, ← hm]
    simp
  change ∫ t : ℝ, (√u - t ^ 2 / (8 * (u * √u)) + 2 * t ^ 4 / (u ^ 3 * √u)) ∂gaussianReal 0 T ≤ _
  rw [e5]
  have h6 : 32 * m ≤ T * u ^ 2 := by
    have h7 : 32 * m ≤ T * u := by
      have := mul_le_mul_of_nonneg_left hu hT'.le
      have e : (T:ℝ) * (1 + 32 * m / T) = T + 32 * m := by field_simp
      linarith
    nlinarith
  have h8 : 2 * m / (u ^ 3 * √u) ≤ T / 16 / (u * √u) := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ u * √u by positivity)
    nlinarith
  have e9 : (T:ℝ) / (8 * (u * √u)) = T / 16 / (u * √u) + T / 16 / (u * √u) := by field_simp; ring
  linarith

end CriticalFK.P348
