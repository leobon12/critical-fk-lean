import CriticalFK.P660Length
import CriticalFK.P660MixedLaw

/-! P1311: the unnormalised mass of the mixed pair stays away from zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1311
open S03 I01

theorem window_mass {k : ℕ} (h : P660.far k ≤ 1) :
    1 ≤ ∑' l, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0 := by
  have h1 : (∑' l, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0) + P660.far k = 2 := by
    rw [← P659.ring_mass k, P660.far, ← ENNReal.tsum_add]
    refine tsum_congr fun l => ?_
    unfold P660.rk
    by_cases hc : centralWindow k l <;> simp [hc]
  by_contra hc
  have h2 := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top ENNReal.one_ne_top h) (not_le.1 hc) h
  rw [h1] at h2
  norm_num at h2

theorem mass_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop, ENNReal.ofReal c ≤ ∫⁻ x, palmWeight P x ∂palmSource := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (P660.far_tendsto.eventually (ge_mem_nhds zero_lt_one))
  refine ⟨Real.exp (-3) / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (K : ℝ)] with P h2 hPK
  have hP : 0 < P := by linarith
  rw [P659.palmWeight_mass P660.ring_law, P659.codeIntensity_mass P660.ring_law, ENNReal.tsum_prod']
  set S := Finset.Icc ⌈P⌉₊ ⌊2 * P⌋₊ with hS
  have one : ∀ k ∈ S, ENNReal.ofReal (Real.exp (-3) / P) ≤ ∑' l : ℕ, if 0 < k ∧ centralWindow k l then
      ENNReal.ofReal (perimeterDensity P k * ringKernel k l) else 0 := by
    intro k hk
    obtain ⟨h3, h4⟩ := Finset.mem_Icc.1 hk
    have h5 : P ≤ k := Nat.ceil_le.1 h3
    have h6 : (k : ℝ) ≤ 2 * P := (Nat.le_floor_iff (by linarith)).1 h4
    have hk0 : (0 : ℝ) < k := by linarith
    have hk1 : 0 < k := by exact_mod_cast hk0
    have hd : Real.exp (-3) / P ≤ perimeterDensity P k := by
      rw [perimeterDensity, ite_eq_left ⟨hP, hk1⟩]
      refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 ?_) hP.le
      have h7 : (k : ℝ) / P ≤ 2 := by rw [div_le_iff₀ hP]; exact h6
      have h8 : P / (k : ℝ) ≤ 1 := by rw [div_le_iff₀ hk0]; linarith
      linarith
    calc _ ≤ ENNReal.ofReal (perimeterDensity P k) * ∑' l, if centralWindow k l then ENNReal.ofReal (ringKernel k l) else 0 :=
          (mul_one _).symm.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hd) (window_mass (hK k (by exact_mod_cast hPK.trans h5))))
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun l => ?_
          by_cases hc : centralWindow k l
          · rw [ite_eq_left hc, ite_eq_left ⟨hk1, hc⟩, ENNReal.ofReal_mul (P659.density_nonneg P k)]
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc h.2), mul_zero]
  refine le_trans ?_ ((Finset.sum_le_sum one).trans (ENNReal.sum_le_tsum S))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc : P / 2 ≤ (S.card : ℝ) := by
    have h3 : (⌈P⌉₊ : ℝ) < P + 1 := Nat.ceil_lt_add_one hP.le
    have h4 : 2 * P < ⌊2 * P⌋₊ + 1 := Nat.lt_floor_add_one _
    have h5 : ⌈P⌉₊ ≤ ⌊2 * P⌋₊ + 1 := by
      have : (⌈P⌉₊ : ℝ) < ⌊2 * P⌋₊ + 1 := by linarith
      exact_mod_cast this.le
    rw [hS, Nat.card_Icc, Nat.cast_sub h5]; push_cast; linarith
  calc Real.exp (-3) / 2 = P / 2 * (Real.exp (-3) / P) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

end CriticalFK.P1311
