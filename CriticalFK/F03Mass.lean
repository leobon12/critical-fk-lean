import CriticalFK.F03Symmetrization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma inversionDensity_continuous {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Continuous (inversionDensity A B) := by
  have hk : Continuous (Function.uncurry
      (fun t θ : ℝ => 1 / (arcSqrt A B θ + sqrt t))) := by
    apply continuous_const.div
    · exact ((arcSqrt_continuous A B).comp continuous_snd).add
        (continuous_sqrt.comp continuous_fst)
    · intro p
      exact ne_of_gt (add_pos_of_pos_of_nonneg (arcSqrt_pos hA hAB.le p.2) (sqrt_nonneg p.1))
  have hi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hk 0 (π / 2)
  unfold inversionDensity angleAverage cutRoot
  exact (by fun_prop : Continuous (fun t : ℝ => sqrt ((t - A) * (B - t)) / (2 * π))).mul
    (hi.const_mul _)

lemma cutRoot_angle {A B θ : ℝ} (hAB : A ≤ B) (hθ : θ ∈ Icc 0 (π / 2)) :
    cutRoot A B (A * cos θ ^ 2 + B * sin θ ^ 2) = (B - A) * sin θ * cos θ := by
  have ht := cos_sq_add_sin_sq θ
  have hs : A * cos θ ^ 2 + B * sin θ ^ 2 - A = (B - A) * sin θ ^ 2 := by
    nlinarith only [congrArg (fun x : ℝ => A * x) ht]
  have hc : B - (A * cos θ ^ 2 + B * sin θ ^ 2) = (B - A) * cos θ ^ 2 := by
    nlinarith only [congrArg (fun x : ℝ => B * x) ht]
  have hsin : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [hθ.2, pi_pos])
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  unfold cutRoot
  rw [hs, hc, show (B - A) * sin θ ^ 2 * ((B - A) * cos θ ^ 2) =
    ((B - A) * sin θ * cos θ) ^ 2 by ring]
  exact sqrt_sq (mul_nonneg (mul_nonneg (sub_nonneg.mpr hAB) hsin) hcos)

/-- The change of variables supplying `1 = E[h(U)/(U+V)]/4` in L3.3. -/
theorem density_mass_angle {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    densityMass A B (inversionDensity A B) =
      angleAverage (fun θ => angleAverage (fun φ =>
        hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ))) / 4 := by
  let T : ℝ → ℝ := fun θ => A * cos θ ^ 2 + B * sin θ ^ 2
  let T' : ℝ → ℝ := fun θ => 2 * (B - A) * sin θ * cos θ
  let g : ℝ → ℝ := fun t => inversionDensity A B t / (2 * sqrt t)
  have hT (θ : ℝ) : HasDerivAt T (T' θ) θ := by
    dsimp only [T, T']
    convert! (((hasDerivAt_cos θ).fun_pow 2).const_mul A).fun_add
      (((hasDerivAt_sin θ).fun_pow 2).const_mul B) using 1
    norm_num
    ring
  have hT' : Continuous T' := by dsimp [T']; fun_prop
  have hTpos (θ : ℝ) : 0 < T θ := by
    have hs := arcSqrt_sq hA.le hAB.le θ
    have hp := arcSqrt_pos hA hAB.le θ
    change 0 < A * cos θ ^ 2 + B * sin θ ^ 2
    nlinarith
  have hg : ContinuousOn g (T '' uIcc 0 (π / 2)) := by
    apply (inversionDensity_continuous hA hAB).continuousOn.div
      (continuous_const.mul continuous_sqrt).continuousOn
    rintro t ⟨θ, _, rfl⟩
    exact ne_of_gt (mul_pos (by norm_num) (sqrt_pos.mpr (hTpos θ)))
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (fun θ (_ : θ ∈ uIcc 0 (π / 2)) => hT θ) hT'.continuousOn hg
  have ht0 : T 0 = A := by simp [T]
  have ht1 : T (π / 2) = B := by simp [T]
  rw [ht0, ht1] at hsub
  have hp (θ : ℝ) : 0 < arcSqrt A B θ := arcSqrt_pos hA hAB.le θ
  have point (θ : ℝ) (hθ : θ ∈ Icc 0 (π / 2)) :
      (g ∘ T) θ * T' θ =
        (1 / (2 * π)) * angleAverage (fun φ =>
          hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ)) := by
    have ht : sqrt (T θ) = arcSqrt A B θ := rfl
    have hd : cutRoot A B (T θ) = (B - A) * sin θ * cos θ := cutRoot_angle hAB.le hθ
    have hd2 : cutRoot A B (T θ) ^ 2 =
        (arcSqrt A B θ ^ 2 - A) * (B - arcSqrt A B θ ^ 2) := by
      have hbds : A ≤ T θ ∧ T θ ≤ B := by
        have hs := arcSqrt_sq hA.le hAB.le θ
        have hlow := arcSqrt_lower hA.le hAB.le θ
        have hupp := arcSqrt_upper hA.le hAB.le θ
        have ha2 := sq_sqrt hA.le
        have hb2 := sq_sqrt ((hA.trans hAB).le)
        have hpa := sqrt_nonneg A
        have hpb := sqrt_nonneg B
        have hpu := (hp θ).le
        constructor <;> dsimp [T] <;> nlinarith
      rw [cutRoot, sq_sqrt (mul_nonneg (sub_nonneg.mpr hbds.1) (sub_nonneg.mpr hbds.2))]
      rw [arcSqrt_sq hA.le hAB.le θ]
    have hh : cutRoot A B (T θ) ^ 2 / arcSqrt A B θ =
        hPolynomial A B (arcSqrt A B θ) := by
      rw [hd2]
      unfold hPolynomial
      field_simp
      ring
    have hav : angleAverage (fun φ =>
        hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ)) =
        hPolynomial A B (arcSqrt A B θ) *
          angleAverage (fun φ => 1 / (arcSqrt A B φ + arcSqrt A B θ)) := by
      rw [← angleAverage_mul]
      apply angleAverage_congr
      intros
      simp only [div_eq_mul_inv, one_mul, add_comm]
    rw [hav, ← hh]
    dsimp only [Function.comp_def, g, T']
    rw [inversionDensity, ht, hd]
    ring
  unfold densityMass
  change (∫ t in A..B, g t) = _
  rw [← hsub]
  calc
    _ = ∫ θ in 0..π / 2, (1 / (2 * π)) * angleAverage (fun φ =>
        hPolynomial A B (arcSqrt A B θ) / (arcSqrt A B θ + arcSqrt A B φ)) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
      exact point
    _ = _ := by
      rw [intervalIntegral.integral_const_mul]
      unfold angleAverage
      ring

theorem inversion_density_mass {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    densityMass A B (inversionDensity A B) =
      (moment A B 1 ^ 2 - A * B * moment A B (-1) ^ 2) / 8 := by
  rw [density_mass_angle hA hAB, averaged_h_symmetrization hA hAB]
  ring

end CriticalFK.F03
