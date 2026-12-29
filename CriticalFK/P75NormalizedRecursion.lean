import CriticalFK.P75DiskRecursion

noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.P75
open S03

def perimeterScale : ℝ≥0∞ := ENNReal.ofReal cStar⁻¹
def normalizedPartition (p : ℕ) : ℝ≥0∞ :=
  perimeterScale^p * diskPartition p X

lemma perimeterScale_sq : perimeterScale^2 = 1/8 := by
  rw [perimeterScale, ← ENNReal.ofReal_pow (inv_nonneg.mpr cStar_pos.le),
    inv_pow, cStar_sq]
  norm_num [ENNReal.ofReal_div_of_pos]

lemma critical_fugacity_scale : ENNReal.ofReal X = (1/2)*perimeterScale := by
  have h : X = (1/2)*cStar⁻¹ := by
    apply (mul_left_cancel₀ cStar_pos.ne')
    rw [cStar_mul_X]
    field_simp [cStar_pos.ne']
  rw [h, ENNReal.ofReal_mul (by norm_num)]
  norm_num [perimeterScale, ENNReal.ofReal_div_of_pos]

lemma normalizedPartition_eq (p : ℕ) : normalizedPartition p =
    ENNReal.ofReal (cStar^(-(p:ℤ))) * diskPartition p X := by
  rw [zpow_neg, zpow_natCast, ← inv_pow,
    ENNReal.ofReal_pow (inv_nonneg.mpr cStar_pos.le)]
  rfl

lemma normalizedPartition_ne_top (hr : S03.E3_3) (p : ℕ) :
    normalizedPartition p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp [perimeterScale]))
    (diskPartition_ne_top_of_recursion hr X_pos le_rfl p)

lemma scale_bridge {p i : ℕ} (hi : i ∈ Finset.range (p-1)) :
    (1/8:ℝ≥0∞)*perimeterScale^i*perimeterScale^(p-2-i) = perimeterScale^p := by
  rw [← perimeterScale_sq, ← pow_add, ← pow_add]
  congr 1
  have := Finset.mem_range.mp hi
  omega

lemma scale_ring {p : ℕ} (hp : 1 ≤ p) (k l : ℕ) :
    (1/4:ℝ≥0∞)*(1/2)^(k+l+1)*perimeterScale^l*perimeterScale^(p+k-1) =
      perimeterScale^p*2*(ENNReal.ofReal X)^(k+1+l) := by
  have hfour : (1/4:ℝ≥0∞) = 2*perimeterScale^2 := by
    rw [perimeterScale_sq]
    simpa using congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞))
      (show (1/4:ℝ≥0) = 2*(1/8) by norm_num)
  rw [hfour, critical_fugacity_scale, mul_pow]
  have hex : 2+l+(p+k-1) = p+(k+1+l) := by omega
  calc
    _ = 2*(1/2)^(k+l+1)*(perimeterScale^2*perimeterScale^l*
        perimeterScale^(p+k-1)) := by ring
    _ = 2*(1/2)^(k+l+1)*(perimeterScale^p*perimeterScale^(k+1+l)) := by
      rw [← pow_add, ← pow_add, hex]
      simp only [pow_add]
    _ = _ := by rw [show k+l+1 = k+1+l by omega]; ring

theorem normalizedPartition_fixed (hr : S03.E3_3) :
    F10.diskStep normalizedPartition = normalizedPartition := by
  funext p
  by_cases hp : p = 0
  · subst p; simp [F10.diskStep, normalizedPartition, diskPartition_zero]
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
  rw [F10.diskStep, if_neg hp, normalizedPartition, hr.1 p hp1 X X_pos.le,
    mul_add]
  simp only [Finset.mul_sum, ← ENNReal.tsum_mul_left]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    dsimp [normalizedPartition]
    calc
      _ = ((1/8)*perimeterScale^i*perimeterScale^(p-2-i))*
          (diskPartition i X*diskPartition (p-2-i) X) := by ring
      _ = _ := by rw [scale_bridge hi]
  · apply tsum_congr
    intro k
    simp only [gasketWeight, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro l
    have hn : k+1+l-1 = k+l := by omega
    rw [hn]
    dsimp [normalizedPartition]
    calc
      _ = (Nat.choose (k+l) l : ℝ≥0∞)*
          ((1/4)*(1/2)^(k+l+1)*perimeterScale^l*perimeterScale^(p+k-1))*
          diskPartition l X*diskPartition (p+k-1) X := by ring
      _ = _ := by rw [scale_ring hp1]; ring

theorem diskCoeff_le_normalizedPartition (hr : S03.E3_3) :
    F10.diskCoeff ≤ normalizedPartition :=
  F10.diskCoeff_le_of_prefixed (normalizedPartition_fixed hr).le

end CriticalFK.P75
