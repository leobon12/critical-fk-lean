import CriticalFK.F03RealInverse
import CriticalFK.F03Endpoints
import CriticalFK.F03Density

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76
open F03

lemma sqrt_mul_Jminus_zero :
    Tendsto (fun s : ℝ => sqrt s*Jminus s) (𝓝[Icc 0 1] 0) (𝓝 0) := by
  let K : ℝ → ℝ → ℝ := fun s θ => sqrt s / arcSqrt s 1 θ
  have hlim : Tendsto (fun s => ∫ θ in 0..π/2, K s θ)
      (𝓝[Icc 0 1] 0) (𝓝 0) := by
    have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (F := K) (f := fun _ => (0:ℝ))
      (l := 𝓝[Icc (0:ℝ) 1] 0) (a := 0) (b := π/2) (fun _ => (1:ℝ))
      (Eventually.of_forall fun s =>
        ((by unfold K arcSqrt; fun_prop : Measurable (K s)).aestronglyMeasurable))
      ?_ intervalIntegrable_const ?_
    · simpa using h
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Eventually.of_forall (fun θ _ => by
        dsimp [K]
        have hn : 0 ≤ sqrt s / arcSqrt s 1 θ :=
          div_nonneg (sqrt_nonneg s) (sqrt_nonneg _)
        rw [abs_of_nonneg hn]
        rcases eq_or_lt_of_le hs.1 with rfl | hs0
        · simp
        · exact (div_le_one (arcSqrt_pos hs0 hs.2 θ)).mpr
            (arcSqrt_lower hs.1 hs.2 θ))
    · exact Eventually.of_forall (fun θ hθ => by
        rw [uIoc_of_le (by positivity : (0:ℝ) ≤ π/2)] at hθ
        have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [pi_pos, hθ.2])
        have hn : arcSqrt 0 1 θ ≠ 0 := by
          simpa [arcSqrt, sqrt_sq_eq_abs, abs_of_pos hs] using hs.ne'
        have hc : Continuous (fun s : ℝ => arcSqrt s 1 θ) := by unfold arcSqrt; fun_prop
        convert! (continuous_sqrt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
          (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hn using 1
        simp)
  have he (s : ℝ) : sqrt s*Jminus s = (2/π)*(∫ θ in 0..π/2, K s θ) := by
    unfold Jminus angleAverage K
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, one_mul]
    ring
  simpa only [he, mul_zero] using hlim.const_mul (2/π)

lemma Jplus_pos_unit {s : ℝ} (hs : s ∈ Icc 0 1) : 0 < Jplus s := by
  have hle : Jplus 0 ≤ Jplus s := by
    apply angleAverage_mono (arcSqrt_continuous 0 1) (arcSqrt_continuous s 1)
    intro θ _
    apply sqrt_le_sqrt
    nlinarith [mul_nonneg hs.1 (sq_nonneg (cos θ))]
  rw [Jplus_zero] at hle
  exact (by positivity : (0:ℝ) < 2/π).trans_le hle

lemma realDelta_continuousOn_unit : ContinuousOn realDelta (Icc 0 1) := by
  intro s hs
  rcases eq_or_lt_of_le hs.1 with rfl | hs0
  · have hlim := (sqrt_mul_Jminus_zero.div
      (Jplus_continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Jplus_pos_unit ⟨le_rfl, zero_le_one⟩).ne').pow 2
    have he : (fun s : ℝ => (sqrt s*Jminus s/Jplus s)^2) =ᶠ[𝓝[Icc 0 1] 0] realDelta := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      dsimp [realDelta]
      rw [div_pow, mul_pow, sq_sqrt hs.1]
      ring
    simpa [ContinuousWithinAt, realDelta] using hlim.congr' he
  · exact ((Jminus_differentiableAt hs0).continuousAt.div
      Jplus_continuous.continuousAt (Jplus_pos_unit hs).ne').pow 2 |>.mul
        continuousAt_id |>.congr_of_eventuallyEq (Eventually.of_forall (fun t => by
          dsimp [realDelta]; ring)) |>.continuousWithinAt

lemma realDelta_zero : realDelta 0 = 0 := by simp [realDelta]

lemma realDelta_one : realDelta 1 = 1 := by
  have hp : Jplus 1 = 1 := by
    simp only [Jplus, arcSqrt, one_mul, cos_sq_add_sin_sq, sqrt_one, angleAverage_const]
  have hm : Jminus 1 = 1 := by
    simp only [Jminus, arcSqrt, one_mul, cos_sq_add_sin_sq, sqrt_one, div_self one_ne_zero,
      angleAverage_const]
  simp [realDelta, hp, hm]

theorem exists_elliptic_parameter {δ : ℝ} (hδ : δ ∈ Ioo 0 1) :
    ∃ s ∈ Ioo 0 1, realDelta s = δ := by
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    realDelta_continuousOn_unit (by simpa [realDelta_zero, realDelta_one] using
      (show δ ∈ Icc 0 1 from ⟨hδ.1.le, hδ.2.le⟩))
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, he⟩
  · intro hz
    subst s
    rw [realDelta_zero] at he
    linarith [hδ.1]
  · intro ho
    subst s
    rw [realDelta_one] at he
    linarith [hδ.2]

/-- Existence of normalized analytic endpoints at every strictly subcritical
value of the inverse activity. No combinatorial moment identity is asserted. -/
theorem exists_normalized_endpoints {q : ℝ} (hq : cStar < q) :
    ∃ A B : ℝ, 0 < A ∧ A < B ∧ moment A B 1 = q ∧
      densityMass A B (inversionDensity A B) = 1 := by
  have hc : 0 < cStar := by unfold cStar; positivity
  have hq0 : 0 < q := hc.trans hq
  have hc2 : cStar^2 = 8 := sq_sqrt (by norm_num)
  have hq2 : 8 < q^2 := by nlinarith
  have hδ : 1-8/q^2 ∈ Ioo (0:ℝ) 1 := by
    constructor
    · have : 8/q^2 < 1 := (div_lt_one (sq_pos_of_pos hq0)).mpr hq2
      linarith
    · have : 0 < 8/q^2 := div_pos (by norm_num) (sq_pos_of_pos hq0)
      linarith
  obtain ⟨s, hs, he⟩ := exists_elliptic_parameter hδ
  have hp := Jplus_pos_unit ⟨hs.1.le, hs.2.le⟩
  let b := q/Jplus s
  have hb : 0 < b := div_pos hq0 hp
  have hA : 0 < s*b^2 := mul_pos hs.1 (sq_pos_of_pos hb)
  have hAB : s*b^2 < b^2 := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hs.2 (sq_pos_of_pos hb)
  have hsimp : s*b^2/b^2 = s := by field_simp
  obtain ⟨hm, hi⟩ := scaled_moments hA hAB
  rw [sqrt_sq hb.le, hsimp] at hm hi
  have hmean : moment (s*b^2) (b^2) 1 = q := by
    rw [hm]
    exact div_mul_cancel₀ q hp.ne'
  have hn : q^2-(s*b^2)*b^2*moment (s*b^2) (b^2) (-1)^2 = 8 := by
    rw [hi]
    have halg : (s*b^2)*b^2*(Jminus s/b)^2 = s*b^2*Jminus s^2 := by
      field_simp
    rw [halg]
    dsimp [b]
    unfold realDelta at he
    field_simp [hq0.ne', hp.ne'] at he ⊢
    nlinarith [he]
  exact ⟨s*b^2, b^2, hA, hAB, hmean, (explicit_normalization_iff hA hAB hmean).mpr hn⟩

end CriticalFK.P76
