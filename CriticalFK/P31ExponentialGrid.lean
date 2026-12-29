import CriticalFK.P31ProductMaximal

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma ofReal_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ENNReal.ofReal (Real.exp (∑ i ∈ s, f i)) =
      ∏ i ∈ s, ENNReal.ofReal (Real.exp (f i)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]

lemma exponential_grid_weighted {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (h1 : ∀ i, 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (Y i ω)) ∂P)
    (u : ℝ) (K : ℕ) :
    ENNReal.ofReal (Real.exp u) *
      P {ω | ∃ k ≤ K, u ≤ ∑ i ∈ Finset.range k, Y i ω} ≤
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range K, Y i ω)) ∂P := by
  have h := product_maximal
    (fun i => (Real.measurable_exp.comp (hY i)).ennreal_ofReal)
    (hi.comp (fun _ x => ENNReal.ofReal (Real.exp x))
      (fun _ => Real.measurable_exp.ennreal_ofReal)) h1 (ENNReal.ofReal (Real.exp u)) K
  simpa only [Function.comp_apply, ← ofReal_exp_sum, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
    Real.exp_le_exp] using h

theorem exponential_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : ℕ → Ω → ℝ}
    (hY : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P)
    (h1 : ∀ i, 1 ≤ ∫⁻ ω, ENNReal.ofReal (Real.exp (Y i ω)) ∂P)
    (u v : ℝ) (K : ℕ)
    (hv : (∫⁻ ω, ENNReal.ofReal (Real.exp (∑ i ∈ Finset.range K, Y i ω)) ∂P) ≤
      ENNReal.ofReal (Real.exp v)) :
    P {ω | ∃ k ≤ K, u ≤ ∑ i ∈ Finset.range k, Y i ω} ≤
      ENNReal.ofReal (Real.exp (v - u)) := by
  have h := (exponential_grid_weighted hY hi h1 u K).trans hv
  have h' := mul_le_mul' (le_refl (ENNReal.ofReal (Real.exp (-u)))) h
  have he : ENNReal.ofReal (Real.exp (-u)) * ENNReal.ofReal (Real.exp u) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    simp
  rw [← mul_assoc, he, one_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add] at h'
  simpa only [sub_eq_neg_add] using h'

end CriticalFK.P31
