import CriticalFK.S13DefsReference
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Bounds

/-! Gaussian summability on the ambient integer lattice, including dimension zero. -/
noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.P309

lemma integer_gaussian_summable (P σ m : ℝ) (hP : 0 < P) (hσ : 0 < σ) :
    Summable (fun k : ℤ => Real.exp (-((k : ℝ) / P - m) ^ 2 / (2 * σ ^ 2))) := by
  have h := HurwitzKernelBounds.summable_f_int 0 (-P * m)
    (t := (2 * σ ^ 2 * P ^ 2 * Real.pi)⁻¹) (by positivity)
  convert h using 1
  ext k
  simp only [HurwitzKernelBounds.f_int, pow_zero, one_mul]
  congr 1
  field_simp
  ring

lemma tsum_fin_prod {A : Type*} (d : ℕ) (w : Fin d → A → ℝ≥0∞) :
    (∑' x : Fin d → A, ∏ i, w i (x i)) = ∏ i, ∑' a, w i a := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).tsum_eq]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, ih (fun i a => w i.succ a), ENNReal.tsum_mul_right]

lemma gaussianWeight_prod {d : ℕ} (P σ : ℝ) (m : Fin d → ℝ) (x : Fin d → ℤ) :
    S13.gaussianWeight P σ m x =
      ∏ i, ENNReal.ofReal (Real.exp (-((x i : ℝ) / P - m i) ^ 2 / (2 * σ ^ 2))) := by
  have he : -(∑ i, ((x i : ℝ) / P - m i) ^ 2) / (2 * σ ^ 2) =
      ∑ i, -((x i : ℝ) / P - m i) ^ 2 / (2 * σ ^ 2) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [S13.gaussianWeight, he, Real.exp_sum]
  exact ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le

lemma gaussianWeight_sum_ne_top {d : ℕ} (P σ : ℝ) (hP : 0 < P) (hσ : 0 < σ)
    (m : Fin d → ℝ) : (∑' x : Fin d → ℤ, S13.gaussianWeight P σ m x) ≠ ⊤ := by
  simp_rw [gaussianWeight_prod]
  rw [tsum_fin_prod (A := ℤ) d (fun i k =>
    ENNReal.ofReal (Real.exp (-((k : ℝ) / P - m i) ^ 2 / (2 * σ ^ 2))))]
  exact ENNReal.prod_ne_top fun i _ => (integer_gaussian_summable P σ (m i) hP hσ).tsum_ofReal_ne_top

end CriticalFK.P309
