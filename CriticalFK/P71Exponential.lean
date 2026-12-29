import CriticalFK.S03StatementsIdentification
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.ExpDecay

/-! The law of `s²/U` for a unit exponential variable `U` has the density `d s`. -/
noncomputable section
open Real MeasureTheory Set
open scoped ENNReal
namespace CriticalFK.P71
open S03

/-- Densities which vanish on the closed negative half-line. -/
theorem density_apply (w : ℝ → ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (volume.withDensity fun y => ENNReal.ofReal (if 0 < y then w y else 0)) A =
      ∫⁻ y in A ∩ Ioi 0, ENNReal.ofReal (w y) := by
  rw [withDensity_apply _ hA, inter_comm A, ← setLIntegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun y => ?_
  by_cases h : 0 < y <;> simp [h]

theorem exponential_probability : IsProbabilityMeasure exponentialLaw := by
  constructor
  rw [exponentialLaw, density_apply _ MeasurableSet.univ, univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (Filter.Eventually.of_forall fun x => (exp_pos _).le), integral_exp_neg_Ioi_zero,
    ENNReal.ofReal_one]

theorem image_inverse {s : ℝ} (hs : 0 < s) (A : Set ℝ) :
    (fun u : ℝ => s ^ 2 / u) '' (A ∩ Ioi 0) = (fun u : ℝ => s ^ 2 / u) ⁻¹' A ∩ Ioi 0 := by
  have h2 : 0 < s ^ 2 := by positivity
  ext u
  constructor
  · rintro ⟨y, ⟨hy, hy0⟩, rfl⟩
    have hy0' : 0 < y := hy0
    refine ⟨?_, div_pos h2 hy0'⟩
    change s ^ 2 / (s ^ 2 / y) ∈ A
    rwa [div_div_cancel₀ h2.ne']
  · rintro ⟨hu, hu0⟩
    exact ⟨s ^ 2 / u, ⟨hu, div_pos h2 hu0⟩, div_div_cancel₀ h2.ne'⟩

theorem exponential_map {s : ℝ} (hs : 0 < s) :
    exponentialLaw.map (fun u : ℝ => s ^ 2 / u) = inverseExponentialLaw s := by
  have h2 : 0 < s ^ 2 := by positivity
  have hm : Measurable fun u : ℝ => s ^ 2 / u := measurable_const.div measurable_id
  ext A hA
  have hd : inverseExponentialLaw s A =
      ∫⁻ y in A ∩ Ioi 0, ENNReal.ofReal (s ^ 2 / y ^ 2 * exp (-s ^ 2 / y)) :=
    density_apply (fun y => s ^ 2 / y ^ 2 * exp (-s ^ 2 / y)) hA
  rw [Measure.map_apply hm hA, exponentialLaw, density_apply _ (hm hA), hd,
    ← image_inverse hs, lintegral_image_eq_lintegral_abs_deriv_mul
      (hA.inter measurableSet_Ioi) (f' := fun y => -(s ^ 2 / y ^ 2))]
  · refine setLIntegral_congr_fun (hA.inter measurableSet_Ioi) fun y hy => ?_
    have h0 : 0 ≤ s ^ 2 / y ^ 2 := by positivity
    simp only [abs_neg, abs_of_nonneg h0]
    rw [← ENNReal.ofReal_mul h0, neg_div]
  · intro y hy
    have hy0 : y ≠ 0 := ne_of_gt hy.2
    have h := (hasDerivAt_inv hy0).const_mul (s ^ 2)
    have he : s ^ 2 * -(y ^ 2)⁻¹ = -(s ^ 2 / y ^ 2) := by ring
    rw [he] at h
    exact h.hasDerivWithinAt
  · intro a ha b hb h
    have ha0 : a ≠ 0 := ne_of_gt ha.2
    have hb0 : b ≠ 0 := ne_of_gt hb.2
    have h' : s ^ 2 / a = s ^ 2 / b := h
    rw [div_eq_div_iff ha0 hb0] at h'
    exact (mul_left_cancel₀ h2.ne' h').symm

theorem inverseExponential_probability_of : S03.inverseExponential_probability := by
  intro s hs
  have h := exponential_map hs
  refine ⟨?_, h⟩
  rw [← h]
  have := exponential_probability
  have hm : Measurable fun u : ℝ => s ^ 2 / u := measurable_const.div measurable_id
  exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ, measure_univ]⟩

end CriticalFK.P71
