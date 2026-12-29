import CriticalFK.F03Arcsine

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma Jplus_zero : Jplus 0 = 2 / π := by
  have he : Jplus 0 = angleAverage sin := by
    apply angleAverage_congr
    intro θ hθ
    simp only [arcSqrt, zero_mul, one_mul, zero_add, sqrt_sq_eq_abs]
    apply abs_of_nonneg
    exact sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  rw [he, angleAverage, integral_sin]
  simp

lemma Jplus_continuous : Continuous Jplus := by
  unfold Jplus angleAverage
  apply Continuous.const_mul
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  unfold Function.uncurry arcSqrt
  fun_prop

theorem critical_cut_limit {A B c : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hAB : ∀ n, A n < B n) (hc : ∀ n, 0 < c n)
    (hmean : ∀ n, moment (A n) (B n) 1 = c n)
    (hnorm : ∀ n, c n ^ 2 - A n * B n * moment (A n) (B n) (-1) ^ 2 = 8)
    (hlim : Tendsto c atTop (𝓝 cStar)) :
    Tendsto (fun n => sqrt (A n)) atTop (𝓝 0) ∧
    Tendsto (fun n => sqrt (B n)) atTop (𝓝 (π * cStar / 2)) ∧
    Tendsto (fun n => c n - sqrt (B n)) atTop (𝓝 (cStar * (1 - π / 2))) ∧
    -cStar < cStar * (1 - π / 2) := by
  have hstar : cStar ^ 2 = 8 := sq_sqrt (by norm_num)
  have ha : Tendsto A atTop (𝓝 0) := by
    apply squeeze_zero (fun n => (hA n).le)
      (fun n => lower_endpoint_bound (hA n) (hAB n) (hnorm n))
    simpa only [hstar, sub_self] using (hlim.pow 2).sub_const 8
  have hb : ∀ n, 8 ≤ B n := by
    intro n
    have h0 := hnorm n
    have h1 := mean_upper (hA n).le (hAB n).le
    rw [hmean n] at h1
    have h2 := sq_sqrt ((hA n).trans (hAB n)).le
    have h3 := hc n
    have h4 := mul_nonneg (mul_nonneg (hA n).le ((hA n).trans (hAB n)).le)
      (sq_nonneg (moment (A n) (B n) (-1)))
    nlinarith
  have hσ : Tendsto (fun n => A n / B n) atTop (𝓝 0) := by
    apply squeeze_zero
      (fun n => div_nonneg (hA n).le (by linarith [hb n]))
      (fun n => div_le_div_of_nonneg_left (hA n).le (by norm_num) (hb n))
    simpa using ha.div_const 8
  have hj : Tendsto (fun n => Jplus (A n / B n)) atTop (𝓝 (2 / π)) := by
    simpa only [Jplus_zero, Function.comp_def] using
      Jplus_continuous.continuousAt.tendsto.comp hσ
  have hβ : Tendsto (fun n => sqrt (B n)) atTop (𝓝 (π * cStar / 2)) := by
    have hβ' := hlim.div hj (ne_of_gt (by positivity : (0 : ℝ) < 2 / π))
    have he : (c / fun n => Jplus (A n / B n)) = (fun n => sqrt (B n)) := by
      funext n
      simp only [Pi.div_apply]
      exact (elliptic_equations (hA n) (hAB n) (hc n) (hmean n) (hnorm n)).1.symm
    rw [he] at hβ'
    convert hβ' using 1
    field_simp
  refine ⟨?_, hβ, ?_, critical_endpoint_gap⟩
  · simpa only [sqrt_zero, Function.comp_def] using continuous_sqrt.continuousAt.tendsto.comp ha
  · have he : cStar - π * cStar / 2 = cStar * (1 - π / 2) := by ring
    have hh : (c - fun n => sqrt (B n)) = (fun n => c n - sqrt (B n)) := by
      funext n
      simp only [Pi.sub_apply]
    simpa only [he, hh] using hlim.sub hβ

/-- A uniform gap for all sufficiently near-critical members of the cut family. -/
theorem eventual_endpoint_gap {A B c : ℕ → ℝ}
    (hA : ∀ n, 0 < A n) (hAB : ∀ n, A n < B n) (hc : ∀ n, 0 < c n)
    (hmean : ∀ n, moment (A n) (B n) 1 = c n)
    (hnorm : ∀ n, c n ^ 2 - A n * B n * moment (A n) (B n) (-1) ^ 2 = 8)
    (hlim : Tendsto c atTop (𝓝 cStar)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n in atTop, -cStar + ε < c n - sqrt (B n) := by
  obtain ⟨_, _, ha, hgap⟩ := critical_cut_limit hA hAB hc hmean hnorm hlim
  refine ⟨(cStar * (1 - π / 2) + cStar) / 2, by linarith, ?_⟩
  exact ha.eventually (eventually_gt_nhds (by linarith))

end CriticalFK.F03
