import CriticalFK.P421Singular

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.P421

lemma shifted_power_bound {x y A e θ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 < A)
    (he : 0 ≤ e) (heθ : e ≤ θ) (hθ1 : θ ≤ 1) (hyx : y ≤ x+1+A) :
    y^e ≤ (A+1)^θ * (1+x^θ) := by
  have hθ : 0 ≤ θ := he.trans heθ
  have hxy : y ≤ (A+1)*(x+1) := by nlinarith [mul_nonneg hA.le hx]
  have h1 := Real.rpow_le_rpow hy hxy he
  rw [Real.mul_rpow (by positivity) (by positivity)] at h1
  have h2 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ A+1 by linarith) heθ
  have h3 := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ x+1 by linarith) heθ
  have h4 := Real.rpow_add_le_add_rpow hx (by norm_num : (0:ℝ)≤1) hθ hθ1
  simp only [Real.one_rpow] at h4
  calc
    _ ≤ (A+1)^e*(x+1)^e := h1
    _ ≤ (A+1)^θ*(x+1)^θ := mul_le_mul h2 h3 (by positivity) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma allowance_bin (R : ℕ) {D P Q A : ℝ} (hR : 0 < (R:ℝ))
    (hD : 0 ≤ D) (hDP : D ≤ P) (hP : 0 < P) (hQ : 0 < Q)
    (hQR : Q*(R:ℝ) ≤ P) (hA : 0 < A) :
    ∃ j : Fin (R+1),
      D+A*Q ≤ (((j:ℕ):ℝ)+A)/(R:ℝ)*P ∧ (((j:ℕ):ℝ)) ≤ D/Q+1 := by
  let x := D*(R:ℝ)/P
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxR : x ≤ R := by
    dsimp [x]
    rw [div_le_iff₀ hP]
    nlinarith
  have hjR : ⌈x⌉₊ ≤ R := Nat.ceil_le.mpr hxR
  refine ⟨⟨⌈x⌉₊,by omega⟩,?_,?_⟩
  · have hxj := Nat.le_ceil x
    have hdj : D ≤ (⌈x⌉₊:ℝ)/(R:ℝ)*P := by
      dsimp [x] at hxj
      rw [div_le_iff₀ hP] at hxj
      rw [div_mul_eq_mul_div, le_div_iff₀ hR]
      nlinarith
    have hq : Q ≤ P/(R:ℝ) := (le_div_iff₀ hR).mpr hQR
    dsimp only
    calc
      D+A*Q ≤ (⌈x⌉₊:ℝ)/(R:ℝ)*P + A*(P/(R:ℝ)) :=
        add_le_add hdj (mul_le_mul_of_nonneg_left hq hA.le)
      _ = _ := by ring
  · have hxq : x ≤ D/Q := by
      dsimp [x]
      rw [div_le_div_iff₀ hP hQ]
      nlinarith [mul_le_mul_of_nonneg_left hQR hD]
    exact (Nat.ceil_lt_add_one hx).le.trans (by linarith)

lemma bin_allowance_range {A : ℝ} (hA : 0 < A) (R : ℕ) (hR : 1 ≤ (R:ℝ))
    (j : Fin (R+1)) :
    0 < (((j:ℕ):ℝ)+A)/(R:ℝ) ∧ (((j:ℕ):ℝ)+A)/(R:ℝ) ≤ A+1 := by
  have hr : 0 < (R:ℝ) := by linarith
  have hj : (((j:ℕ):ℝ)) ≤ R := by exact_mod_cast (show j.val ≤ R by omega)
  constructor
  · positivity
  · rw [div_le_iff₀ hr]
    nlinarith

lemma bin_power_weight {C A R x j e θ : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hR : 0 < R) (hx : 0 ≤ x) (hj : 0 ≤ j)
    (hjx : j ≤ x+1) (he : 0 ≤ e) (heθ : e ≤ θ) (hθ1 : θ ≤ 1) :
    ENNReal.ofReal (C*((j+A)/R)^e) ≤
      ENNReal.ofReal ((C*(A+1)^θ)*R^(-e)) * ENNReal.ofReal (1+x^θ) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hpow := shifted_power_bound hx (show 0 ≤ j+A by positivity) hA he heθ hθ1
    (show j+A ≤ x+1+A by linarith)
  rw [Real.div_rpow (by positivity) hR.le, div_eq_mul_inv, ← Real.rpow_neg hR.le]
  have h := mul_le_mul_of_nonneg_left hpow (show 0 ≤ C*R^(-e) by positivity)
  nlinarith

end CriticalFK.P421
