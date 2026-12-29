import CriticalFK.P578Laws
import CriticalFK.P393

/-! A bridge loses between `a P` and `b P` slots with probability of order `1/r`. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1500
open CriticalFK.I01 CriticalFK.P578

theorem loss_mass : LossMass := by
  intro a b ha hab
  have hb : 0 < b := ha.trans hab
  obtain ⟨-, -, ⟨C₁, C₂, h1, -, hf⟩, -⟩ := P75.U3_criticalDisk_of P73.E3_3_of
  have hs : 0 < S03.cStar := by unfold S03.cStar F03.cStar; positivity
  set s := S03.cStar⁻¹ ^ 2 with hsdef
  have hs0 : 0 < s := by positivity
  have hpi := Real.pi_pos
  refine ⟨(b - a) / 2 * (s * C₁ / (8 * b ^ 2)) * (Real.pi ^ 2 / 2),
    max (Real.exp 8) (max (1 / a ^ 2) (max (1 / b) (2 / (b - a)))),
    by have := sub_pos.2 hab; positivity, fun r hr side => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hr
  obtain ⟨r1, r2, r3, r4⟩ := hr
  have hba := sub_pos.2 hab
  have hr0 : 0 < r := (Real.exp_pos 8).trans_le r1
  have hl : 8 ≤ Real.log r := by rwa [Real.le_log_iff_exp_le hr0]
  have u1 : r ≤ unitPerimeter r := (P393.clock_upper r1).1
  have hPe : unitPerimeter r = (2 / Real.pi ^ 2) * r * Real.log r := rfl
  set P := unitPerimeter r
  have hP0 : 0 < P := by linarith
  rw [div_le_iff₀ (by positivity)] at r2 r3 r4
  have q3 : 1 ≤ b * P := by nlinarith
  have q4 : 2 ≤ (b - a) * P := by nlinarith
  set t := s * C₁ * Real.log r / (8 * b ^ 2 * P ^ 2) with ht
  have ht0 : 0 ≤ t := by positivity
  have key : ∀ j : ℕ, a * P ≤ j → (j : ℝ) ≤ b * P → t ≤ S08.markedWeight (.bridge side j) := by
    intro j hj hj'
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    have l1 : Real.log r ≤ 2 * Real.log ((j : ℝ) + 2) := by
      calc Real.log r ≤ Real.log (((j : ℝ) + 2) ^ 2) := by
            refine Real.log_le_log hr0 ?_
            have : a * r ≤ (j : ℝ) + 2 := by nlinarith
            calc r ≤ r * (r * a ^ 2) := by nlinarith
              _ = (a * r) ^ 2 := by ring
              _ ≤ _ := by gcongr
        _ = _ := by rw [Real.log_pow]; norm_num
    have l2 : (j : ℝ) + 1 ≤ 2 * b * P := by linarith
    show t ≤ s * S03.f j
    calc t = s * (C₁ * (Real.log r / 2) / (2 * b * P) ^ 2) := by rw [ht]; field_simp; ring
      _ ≤ s * (C₁ * Real.log ((j : ℝ) + 2) / ((j : ℝ) + 1) ^ 2) := by
          have : 0 < Real.log ((j : ℝ) + 2) := by linarith
          gcongr; linarith
      _ ≤ _ := by gcongr; exact (hf j).1
  set B := Finset.Icc ⌈a * P⌉₊ ⌊b * P⌋₊
  have hB : (b - a) / 2 * P ≤ B.card := by
    have e1 : (⌈a * P⌉₊ : ℝ) < a * P + 1 := Nat.ceil_lt_add_one (by positivity)
    have e2 : b * P < ⌊b * P⌋₊ + 1 := Nat.lt_floor_add_one _
    have e3 : ⌊b * P⌋₊ + 1 ≤ B.card + ⌈a * P⌉₊ := by rw [Nat.card_Icc]; omega
    have e4 : ((⌊b * P⌋₊ : ℝ) + 1) ≤ B.card + ⌈a * P⌉₊ := by exact_mod_cast e3
    linarith
  have hc : (b - a) / 2 * (s * C₁ / (8 * b ^ 2)) * (Real.pi ^ 2 / 2) / r =
      (b - a) / 2 * P * t := by
    rw [ht, hPe]
    have : Real.log r ≠ 0 := by linarith
    field_simp
  rw [hc]
  calc ENNReal.ofReal ((b - a) / 2 * P * t) ≤ ENNReal.ofReal (B.card * t) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hB ht0)
    _ = ∑ _j ∈ B, ENNReal.ofReal t := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ B, _ := Finset.sum_le_sum fun j hj => by
        have hj1 := Finset.mem_Icc.1 hj
        have g1 : a * P ≤ j := Nat.ceil_le.1 hj1.1
        have g2 : (j : ℝ) ≤ b * P := (Nat.le_floor_iff (by positivity)).1 hj1.2
        rw [ite_eq_left ⟨g1, g2⟩]
        exact ENNReal.ofReal_le_ofReal (key j g1 g2)
    _ ≤ _ := ENNReal.sum_le_tsum B

end CriticalFK.P1500
