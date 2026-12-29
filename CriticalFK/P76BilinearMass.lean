import CriticalFK.P76SubcriticalRecursion

noncomputable section
open scoped NNReal ENNReal BigOperators

namespace CriticalFK.P76
open F10

def diskBilinear (f g : ℕ → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  (1/8) * (∑ i ∈ Finset.range p, f i * g (p-1-i)) +
    (1/4) * ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞) * f l * g (p+k)

lemma tsum_bridge_bilinear (f g : ℕ → ℝ≥0∞) :
    (∑' p, ∑ i ∈ Finset.range p, f i*g (p-1-i)) =
      (∑' i, f i)*(∑' j, g j) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_sub_cancel]
  rw [← tsum_triangle (fun i j => f i*g j)]
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

lemma tsum_face_bilinear_reindex (f g : ℕ → ℝ≥0∞) :
    (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞)*f l*g (p+k)) =
      ∑' j, ∑' l, g j*f l*(nbCumulative j l : ℝ≥0∞) := by
  rw [tsum_shift_triangle (fun k j => ∑' l, (nbKernel k l : ℝ≥0∞)*f l*g j)]
  apply tsum_congr
  intro j
  calc
    _ = ∑' k : Fin (j+1), ∑' l, (nbKernel k l : ℝ≥0∞)*f l*g j := by
      rw [tsum_fintype]
      exact (Fin.sum_univ_eq_sum_range
        (fun k => ∑' l, (nbKernel k l : ℝ≥0∞)*f l*g j) (j+1)).symm
    _ = _ := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro l
      rw [tsum_fintype, coe_nbCumulative]
      rw [Fin.sum_univ_eq_sum_range
        (fun k => (nbKernel k l : ℝ≥0∞)*f l*g j) (j+1)]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring

lemma tsum_face_bilinear_sym (f g : ℕ → ℝ≥0∞) :
    (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞)*f l*g (p+k)) +
      (∑' p, ∑' k, ∑' l, (nbKernel k l : ℝ≥0∞)*g l*f (p+k)) =
        (∑' i, f i)*(∑' j, g j) := by
  rw [tsum_face_bilinear_reindex, tsum_face_bilinear_reindex]
  nth_rw 2 [ENNReal.tsum_comm]
  rw [← ENNReal.tsum_add]
  simp_rw [← ENNReal.tsum_add]
  calc
    _ = ∑' j, ∑' l, g j*f l := by
      apply tsum_congr
      intro j
      apply tsum_congr
      intro l
      rw [mul_comm (f l) (g j), ← mul_add, ← ENNReal.coe_add,
        nbCumulative_complement, ENNReal.coe_one, mul_one]
    _ = _ := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      exact mul_comm _ _

theorem diskBilinear_sum_sym (f g : ℕ → ℝ≥0∞) :
    (∑' p, diskBilinear f g p) + (∑' p, diskBilinear g f p) =
      (1/2)*((∑' i, f i)*(∑' j, g j)) := by
  simp only [diskBilinear, ENNReal.tsum_add, ENNReal.tsum_mul_left,
    tsum_bridge_bilinear]
  rw [show (∑' i, g i)*(∑' j, f j) = (∑' i, f i)*(∑' j, g j) by ring]
  rw [show ∀ a b d : ℝ≥0∞, (a+b)+(a+d) = (a+a)+(b+d) by intros; ring]
  rw [← mul_add (1/4 : ℝ≥0∞), tsum_face_bilinear_sym, ← add_mul, ← add_mul]
  congr 1
  simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
    (show (1/8 : ℝ≥0)+(1/8)+1/4 = 1/2 by norm_num)

lemma diskBilinear_self (f : ℕ → ℝ≥0∞) (p : ℕ) :
    diskBilinear f f p = diskStep f (p+1) := by
  simp only [diskBilinear, diskStep, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    ↓reduceIte, Nat.add_one_sub_one, coe_nbKernel,
    show ∀ p k : ℕ, p+1+k-1=p+k by omega,
    show ∀ p i : ℕ, p+1-2-i=p-1-i by omega]

end CriticalFK.P76
