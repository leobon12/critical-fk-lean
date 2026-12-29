import CriticalFK.P76SubcriticalRecursion
import CriticalFK.P76Admissibility
import CriticalFK.P73Exhaustion
import CriticalFK.P70Units

noncomputable section
open scoped ENNReal BigOperators

namespace CriticalFK.P76
open S03

def normalizedPartition (x : ℝ) (p : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2*x) ^ p * diskPartition p x

lemma rawDiskStep_of_recursion (hr : S03.E3_3) {x : ℝ} (hx : 0 ≤ x) :
    P73.rawDiskStep x (fun p => diskPartition p x) = fun p => diskPartition p x := by
  funext p
  by_cases hp : p = 0
  · subst p; simp [P73.rawDiskStep, diskPartition_zero]
  rw [hr.1 p (Nat.one_le_iff_ne_zero.mpr hp) x hx]
  simp only [P73.rawDiskStep, hp, ↓reduceIte, gasketWeight, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, show ∀ j l : ℕ, j+1+l-1 = j+l by omega]

lemma normalized_bridge {q : ℝ≥0∞} {p i : ℕ} (hi : i < p-1) :
    q^p = q^2 * (q^i * q^(p-2-i)) := by
  simp only [← pow_add]
  congr 1
  omega

lemma normalized_ring {q u : ℝ≥0∞} (hu : u = q*(1/2))
    {p : ℕ} (hp : 0 < p) (j l : ℕ) :
    q^p * (2*u^(j+1+l)) =
      (2*q^2) * ((1/2)^(j+l+1) * (q^l*q^(p+j-1))) := by
  rw [hu, mul_pow]
  have he : q^p*q^(j+1+l) = q^2*(q^l*q^(p+j-1)) := by
    simp only [← pow_add]
    congr 1
    omega
  calc
    _ = 2 * (1/2)^(j+1+l) * (q^p*q^(j+1+l)) := by ring
    _ = _ := by rw [he, show j+1+l = j+l+1 by omega]; ring

lemma rawDiskStep_normalize (x : ℝ) (q : ℝ≥0∞)
    (hq : ENNReal.ofReal x = q*(1/2)) (b : ℕ → ℝ≥0∞) (p : ℕ) :
    q^p * P73.rawDiskStep x b p =
      parameterStep (8*q^2) (fun i => q^i*b i) p := by
  by_cases hp : p = 0
  · simp [hp, P73.rawDiskStep, parameterStep]
  have hc8 : (8 : ℝ≥0∞)*(1/8) = 1 := by
    rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  have hc4 : (8 : ℝ≥0∞)*(1/4) = 2 := by
    rw [show (8 : ℝ≥0∞) = 2*4 by norm_num, one_div, mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  have h8 (v : ℝ≥0∞) : (8*q^2)*(1/8*v) = q^2*v := by
    calc
      _ = ((8 : ℝ≥0∞)*(1/8))*(q^2*v) := by ring
      _ = _ := by rw [hc8, one_mul]
  have h4 (v : ℝ≥0∞) : (8*q^2)*(1/4*v) = (2*q^2)*v := by
    calc
      _ = ((8 : ℝ≥0∞)*(1/4))*(q^2*v) := by ring
      _ = _ := by rw [hc4]; ring
  simp only [P73.rawDiskStep, parameterStep, F10.diskStep, hp, ↓reduceIte, mul_add]
  congr 1
  · rw [h8]
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [normalized_bridge (q := q) (Finset.mem_range.mp hi)]
    ring
  · rw [h4]
    simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro j
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro l
    calc
      _ = (q^p*(2*ENNReal.ofReal x^(j+1+l))) *
          ((Nat.choose (j+l) l : ℝ≥0∞)*b l*b (p+j-1)) := by ring
      _ = _ := by rw [normalized_ring hq (Nat.pos_of_ne_zero hp) j l]; ring

lemma ofReal_activity_half {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal x = ENNReal.ofReal (2*x)*(1/2) := by
  have hh : (1/2 : ℝ≥0∞) = ENNReal.ofReal (1/2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  rw [hh, ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) hx)]
  congr 1
  ring

theorem normalizedPartition_fixed (hr : S03.E3_3) {x : ℝ} (hx : 0 ≤ x) :
    parameterStep (8*ENNReal.ofReal (2*x)^2) (normalizedPartition x) =
      normalizedPartition x := by
  funext p
  unfold normalizedPartition
  rw [← rawDiskStep_normalize x _ (ofReal_activity_half hx)]
  rw [rawDiskStep_of_recursion hr hx]

lemma activity_parameter_lt_one {x : ℝ} (hx : 0 ≤ x) (hxX : x < X) :
    8*ENNReal.ofReal (2*x)^2 < 1 := by
  have hX := P70.units_constants.1
  have hX2 := P70.units_constants.2.2.1
  have he : 8*ENNReal.ofReal (2*x)^2 = ENNReal.ofReal (32*x^2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 8,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  rw [he, ENNReal.ofReal_lt_one]
  nlinarith

lemma activity_parameter_critical : 8*ENNReal.ofReal (2*X)^2 = 1 := by
  rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) P70.units_constants.1.le),
    ← ENNReal.ofReal_ofNat 8,
    ← ENNReal.ofReal_mul (by norm_num)]
  have hX2 := P70.units_constants.2.2.1
  have he : (8 : ℝ)*(2*X)^2 = 1 := by nlinarith
  rw [he, ENNReal.ofReal_one]

lemma normalizedPartition_mono (p : ℕ) {x y : ℝ} (hx : x ≤ y) :
    normalizedPartition x p ≤ normalizedPartition y p := by
  unfold normalizedPartition
  apply mul_le_mul _ (diskPartition_mono p hx) zero_le zero_le
  apply pow_le_pow_left₀ zero_le
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CriticalFK.P76
