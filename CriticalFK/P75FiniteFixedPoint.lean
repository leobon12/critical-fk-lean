import CriticalFK.F10DiskFixedPoint
import Mathlib.Data.Nat.Choose.Sum

noncomputable section
open scoped ENNReal BigOperators
open Filter
namespace CriticalFK.P75
open F10

lemma central_choose_lower (n : ℕ) :
    (4:ℝ)^n ≤ (2*n+1)*(Nat.choose (n+n) n:ℝ) := by
  have h : (2:ℕ)^(2*n) ≤ (2*n+1)*Nat.choose (2*n) n := by
    rw [← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _ ∈ Finset.range (2*n+1), Nat.choose (2*n) n := by
        apply Finset.sum_le_sum
        intro i _
        simpa using Nat.choose_le_middle i (2*n)
      _ = _ := by simp
  have he : (2:ℝ)^(2*n) = 4^n := by rw [pow_mul]; norm_num
  have hh : (2:ℝ)^(2*n) ≤ (2*n+1)*(Nat.choose (2*n) n:ℝ) := by exact_mod_cast h
  rw [he] at hh
  simpa only [two_mul] using hh

lemma fixed_diagonal_bound {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) (n : ℕ) :
    (f n).toReal^2 ≤ 8*(2*n+1)*(f 1).toReal := by
  have hd : (1/4:ℝ≥0∞)*(Nat.choose (n+n) n:ℝ≥0∞)*(1/2)^(n+n+1)*f n*f n ≤ f 1 := by
    have h1 := ENNReal.le_tsum (f := fun k => ∑' l : ℕ,
      (Nat.choose (k+l) l:ℝ≥0∞)*(1/2)^(k+l+1)*f l*f (1+k-1)) n
    have h2 := ENNReal.le_tsum (f := fun l : ℕ =>
      (Nat.choose (n+l) l:ℝ≥0∞)*(1/2)^(n+l+1)*f l*f (1+n-1)) n
    have hh := mul_le_mul (le_refl (1/4:ℝ≥0∞)) (h2.trans h1) zero_le zero_le
    have hh' : (1/4:ℝ≥0∞)*(Nat.choose (n+n) n:ℝ≥0∞)*(1/2)^(n+n+1)*f n*f n
        ≤ diskStep f 1 := by
      simpa [diskStep, mul_assoc] using hh
    exact hh'.trans (hf 1)
  have hd' := ENNReal.toReal_mono (hfin 1) hd
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofNat,
    ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_natCast] at hd'
  have he : (1/2:ℝ)^(n+n+1) = (1/2)*(4^n)⁻¹ := by
    rw [pow_add, pow_add, ← mul_pow]
    norm_num
    simp only [one_div, inv_pow, mul_comm]
  have hpos : (0:ℝ) < 4^n := by positivity
  rw [he] at hd'
  have hc := central_choose_lower n
  have hh := mul_le_mul_of_nonneg_right hd' (show 0 ≤ 8*(4:ℝ)^n by positivity)
  field_simp at hh
  have hcn := mul_le_mul_of_nonneg_right hc (sq_nonneg (f n).toReal)
  have hprod : (4:ℝ)^n*(f n).toReal^2 ≤
      (4:ℝ)^n*(8*(2*n+1)*(f 1).toReal) := by
    nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (2*n+1:ℝ) by positivity)]
  exact (mul_le_mul_iff_right₀ hpos).mp hprod

lemma fixed_polynomial_bound {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) (n : ℕ) :
    (f n).toReal ≤ (8*(f 1).toReal+1)*(2*n+1) := by
  have hd := fixed_diagonal_bound hf hfin n
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg n
  nlinarith [sq_nonneg ((f n).toReal-1/2)]

lemma damped_fixed_summable {f : ℕ → ℝ≥0∞} (hf : diskStep f ≤ f)
    (hfin : ∀ n, f n ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n => r^n*(f n).toReal) := by
  have hgeom := summable_geometric_of_lt_one hr hr1
  have hngeom : Summable (fun n : ℕ => (n:ℝ)*r^n) := by
    simpa only [pow_one] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 (r := r)
        (by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1)).of_norm
  have hh := ((hngeom.mul_left 2).add hgeom).mul_left (8*(f 1).toReal+1)
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hh
  intro n
  convert! mul_le_mul_of_nonneg_left (fixed_polynomial_bound hf hfin n)
    (pow_nonneg hr n) using 1 <;> ring

end CriticalFK.P75
