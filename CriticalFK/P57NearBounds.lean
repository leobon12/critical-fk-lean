import CriticalFK.P57OnePoint
import CriticalFK.P57Factorization

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57
open S31

def startConstant (b : ℝ) : ℝ := (4 + 4 * Real.sqrt (2 / Real.pi)) * Real.exp (2 * b)

lemma startConstant_pos (b : ℝ) : 0 < startConstant b := by unfold startConstant; positivity

lemma startConstant_ge (b : ℝ) : 4 * Real.exp (2 * b) ≤ startConstant b := by
  dsimp [startConstant]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) (Real.exp_pos (2 * b)).le]

lemma cond_nonneg {b n T : ℝ} (hT : 0 ≤ T) (hnT : n ≤ T) {k : Option ℝ}
    (hk : KindOK k) (β : ℝ) : 0 ≤ cond b n k T β := by
  rw [← raw_integral hnT]
  exact integral_nonneg fun w => raw_nonneg hT hnT hk (β, w)

lemma cond_start_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    (hS : S31.B4_Survival) {b n T : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (β : ℝ) :
    cond b n k T β ≤ startConstant b * (1 + Real.sqrt n) * Real.exp (2 * n - barrier n / 2) := by
  have hnpos : 0 < n := by linarith
  have hsn := Real.sqrt_nonneg n
  have he := (Real.exp_pos (2 * n - barrier n / 2)).le
  have hbase : 4 * Real.exp (2 * b) ≤ startConstant b * (1 + Real.sqrt n) := by
    nlinarith [startConstant_ge b, mul_nonneg (startConstant_pos b).le hsn]
  cases k with
  | some δ =>
    exact (phi_start_bound hM hH hb hnpos hT (hk δ rfl) β).trans
      (mul_le_mul_of_nonneg_right hbase he)
  | none =>
    change phiSH b n T β ≤ _
    by_cases hR : barrier n ≤ b + 2 * n - β
    · have hr : 0 ≤ b + 2 * n - β := (Real.rpow_nonneg hnpos.le _).trans hR
      by_cases hlong : 2 * n ≤ T
      · have hh := phiSH_harmonic_bound hS (b := b) hnpos hlong β
        rw [max_eq_right hr] at hh
        have hw := endpoint_weight_bound hb hnpos.le (show (0 : ℝ) ∈ Icc 0 1 by norm_num) hr
        rw [show b + 2 * n - (b + 2 * n - β) = β by ring] at hw
        norm_num only [sub_zero, show (2 : ℝ) ^ 2 = 4 by norm_num] at hw
        rw [show 4 * n / 2 = 2 * n by ring] at hw
        have hw' : Real.exp (2 * β - 2 * n) * S31.weight 0 (b + 2 * n - β) ≤
            4 * Real.exp (2 * b) * Real.exp (2 * n - barrier n / 2) := by
          exact hw.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (show 2 * n - (b + 2 * n - β) / 2 ≤
              2 * n - barrier n / 2 by linarith)) (by positivity))
        have hh' := hh.trans (mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg _))
        have hc : Real.sqrt (2 / Real.pi) * (4 * Real.exp (2 * b)) ≤
            startConstant b * (1 + Real.sqrt n) := by
          dsimp [startConstant]
          nlinarith [Real.exp_pos (2 * b),
            mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) (Real.exp_pos (2 * b)).le,
            mul_nonneg (startConstant_pos b).le hsn]
        exact hh'.trans (by nlinarith [mul_le_mul_of_nonneg_right hc he])
      · have hh := phiSH_short_bound (b := b) (n := n) (T := T) β
        have ht : Real.sqrt T ≤ 2 * Real.sqrt n := by
          have hh := Real.sqrt_le_sqrt (show T ≤ 4 * n by linarith)
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
          norm_num at hh
          exact hh
        have heβ : Real.exp (2 * β - 2 * n) ≤
            Real.exp (2 * b) * Real.exp (2 * n - barrier n / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          nlinarith [Real.rpow_nonneg hnpos.le (1 / 8 : ℝ)]
        have hh' := hh.trans (mul_le_mul ht heβ (Real.exp_pos _).le (by positivity))
        have hc : 2 * Real.sqrt n * Real.exp (2 * b) ≤ startConstant b * (1 + Real.sqrt n) := by
          nlinarith [startConstant_ge b, Real.exp_pos (2 * b),
            mul_le_mul_of_nonneg_right (startConstant_ge b) hsn]
        exact hh'.trans (by nlinarith [mul_le_mul_of_nonneg_right hc he])
    · rw [phiSH, brownGood_null hT (lt_of_not_ge hR), ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (startConstant_pos b).le (by positivity)) he

lemma density_nonneg {U : Window} {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnT : n ≤ T) {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℂ) :
    0 ≤ density b n k T h x := by
  cases k with
  | none => exact (goodSHDensity_bounds hb hT hnT h x).1
  | some δ => exact (goodDensity_bounds hb hT hnT (hk δ rfl) h x).1

lemma density_start_mono {U : Window} {b n u T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnu : n ≤ u) (huT : u ≤ T) {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℂ) :
    density b n k T h x ≤ density b u k T h x := by
  have hsub : goodEvent b n T h x → goodEvent b u T h x :=
    fun hg s hs => hg s ⟨hnu.trans hs.1, hs.2⟩
  by_cases hg : goodEvent b n T h x
  · cases k <;> simp [density, goodDensity, goodSHDensity, hg, hsub hg]
  · have hz : density b n k T h x = 0 := by
      cases k <;> simp [density, goodDensity, goodSHDensity, hg]
    rw [hz]
    exact density_nonneg hb hT huT hk h x

lemma suppression_time_bound {T u : ℝ} (hT : 1 ≤ T) (hTu : T ≤ u) :
    Real.exp (2 * T - barrier T / 2) ≤ Real.exp (2 * u - barrier u / 4) := by
  have hT0 : 0 ≤ T := by linarith
  have hu : 1 ≤ u := hT.trans hTu
  have hbT : 0 ≤ barrier T := Real.rpow_nonneg hT0 _
  have hbu : barrier u ≤ u := Real.rpow_le_self_of_one_le hu (by norm_num)
  apply Real.exp_le_exp.mpr
  by_cases hsmall : 2 * T ≤ u
  · linarith
  · have hh := Real.rpow_le_rpow (by linarith : 0 ≤ u) (le_of_not_ge hsmall) (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hT0] at hh
    have htwo : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have hb : barrier u ≤ 2 * barrier T := hh.trans (mul_le_mul_of_nonneg_right htwo hbT)
    linarith

lemma polynomial_bound {u : ℝ} (hu : 1 ≤ u) : (1 + Real.sqrt u) * Real.sqrt u ≤ (1 + u) ^ 2 := by
  have hs1 : 1 ≤ Real.sqrt u := by simpa using Real.sqrt_le_sqrt hu
  have hs0 := Real.sqrt_nonneg u
  have hsq := Real.sq_sqrt (show 0 ≤ u by linarith)
  have hs : Real.sqrt u ≤ u := by nlinarith
  nlinarith [sq_nonneg u]

end CriticalFK.P57
