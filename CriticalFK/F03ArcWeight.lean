import CriticalFK.F03Mass

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

def cutParam (A B θ : ℝ) : ℝ := A * cos θ ^ 2 + B * sin θ ^ 2

def arcWeight (A B t : ℝ) : ℝ := 1 / cutRoot A B t

lemma cutParam_hasDerivAt (A B θ : ℝ) :
    HasDerivAt (cutParam A B) (2 * (B - A) * sin θ * cos θ) θ := by
  unfold cutParam
  convert! (((hasDerivAt_cos θ).fun_pow 2).const_mul A).fun_add
    (((hasDerivAt_sin θ).fun_pow 2).const_mul B) using 1
  norm_num
  ring

lemma cutParam_continuous (A B : ℝ) : Continuous (cutParam A B) := by
  unfold cutParam
  fun_prop

lemma cutParam_zero (A B : ℝ) : cutParam A B 0 = A := by simp [cutParam]

lemma cutParam_half_pi (A B : ℝ) : cutParam A B (π / 2) = B := by simp [cutParam]

lemma sin_cos_pos_of_angle {θ : ℝ} (hθ : θ ∈ Ioo 0 (π / 2)) :
    0 < sin θ ∧ 0 < cos θ := by
  constructor
  · exact sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
  · exact cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩

/-- The arcsine substitution, for an arbitrary real integrand. -/
lemma integral_div_cutRoot {A B : ℝ} (hAB : A < B) (f : ℝ → ℝ) :
    (∫ s in A..B, f s / cutRoot A B s) =
      2 * ∫ θ in 0..π / 2, f (cutParam A B θ) := by
  have hp : (0 : ℝ) ≤ π / 2 := by positivity
  have hs := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (f := cutParam A B) (f' := fun θ => 2 * (B - A) * sin θ * cos θ)
    (g := fun s => f s / cutRoot A B s) (a := 0) (b := π / 2)
    (cutParam_continuous A B).continuousOn
    (fun θ _ => cutParam_hasDerivAt A B θ)
    (by
      intro θ hθ
      rw [min_eq_left hp, max_eq_right hp] at hθ
      obtain ⟨hsi, hco⟩ := sin_cos_pos_of_angle hθ
      positivity)
  rw [cutParam_zero, cutParam_half_pi] at hs
  rw [← hs]
  calc
    _ = ∫ θ in 0..π / 2, 2 * f (cutParam A B θ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hp
      intro θ hθ
      obtain ⟨hsi, hco⟩ := sin_cos_pos_of_angle hθ
      dsimp only [Function.comp_def]
      rw [show cutRoot A B (cutParam A B θ) = (B - A) * sin θ * cos θ from
        cutRoot_angle hAB.le ⟨hθ.1.le, hθ.2.le⟩]
      field_simp [ne_of_gt (sub_pos.mpr hAB)]
    _ = _ := intervalIntegral.integral_const_mul _ _

lemma integral_arcWeight {A B : ℝ} (hAB : A < B) :
    (∫ s in A..B, arcWeight A B s) = π := by
  rw [show arcWeight A B = (fun s => 1 / cutRoot A B s) from rfl,
    integral_div_cutRoot hAB]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  ring

lemma arcWeight_intervalIntegrable {A B : ℝ} (hAB : A < B) :
    IntervalIntegrable (arcWeight A B) volume A B := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  rw [integral_arcWeight hAB]
  exact pi_ne_zero

lemma arcWeight_continuousOn {A B : ℝ} (hAB : A < B) :
    ContinuousOn (arcWeight A B) (Ioo A B) := by
  unfold arcWeight cutRoot
  apply continuousOn_const.div
  · fun_prop
  · intro t ht
    exact ne_of_gt (sqrt_pos.mpr (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))

end CriticalFK.F03
