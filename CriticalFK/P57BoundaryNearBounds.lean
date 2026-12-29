import CriticalFK.P57BoundaryOnePoint
import CriticalFK.P57BoundaryFactorization

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P57.Boundary
open S31 (brownLaw brownGood brownRho brownQ brownQInf brownAlive diskRegular)
open S32

def startConstant (b : ℝ) : ℝ := (12 + 12 * Real.sqrt (2 / Real.pi)) * Real.exp (criticalExponent * b)

lemma startConstant_pos (b : ℝ) : 0 < startConstant b := by unfold startConstant; positivity

lemma startConstant_ge (b : ℝ) : 12 * Real.exp (criticalExponent * b) ≤ startConstant b := by
  dsimp [startConstant]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) (Real.exp_pos (criticalExponent * b)).le]

lemma cond_nonneg {b n T : ℝ} (hT : 0 ≤ T) (hnT : n ≤ T) {k : Option ℝ}
    (hk : KindOK k) (β : ℝ) : 0 ≤ cond b n k T β := by
  rw [← raw_integral hnT]
  exact integral_nonneg fun w => raw_nonneg hT hnT hk (β, w)

lemma cond_start_bound (hM : S31.B0_Measurability) (hH : S31.B1_Harmonic)
    (hS : S31.B4_Survival) {b n T : ℝ} (hb : 0 ≤ b) (hn : 1 ≤ n) (hT : n ≤ T)
    {k : Option ℝ} (hk : KindOK k) (β : ℝ) :
    cond b n k T β ≤ startConstant b * (1 + Real.sqrt n) * Real.exp (n - barrier n / 2) := by
  have hnpos : 0 < n := by linarith
  have hsn := Real.sqrt_nonneg n
  have he := (Real.exp_pos (n - barrier n / 2)).le
  have hbase : 12 * Real.exp (criticalExponent * b) ≤ startConstant b * (1 + Real.sqrt n) := by
    nlinarith [startConstant_ge b, mul_nonneg (startConstant_pos b).le hsn]
  cases k with
  | some δ =>
    exact (phi_start_bound hM hH hb hnpos hT (hk δ rfl) β).trans
      (mul_le_mul_of_nonneg_right hbase he)
  | none =>
    change phiSH b n T β ≤ _
    by_cases hR : barrier n ≤ b + criticalExponent * n - β
    · have hr : 0 ≤ b + criticalExponent * n - β := (Real.rpow_nonneg hnpos.le _).trans hR
      by_cases hlong : 2 * n ≤ T
      · have hh := phiSH_harmonic_bound hS (b := b) hnpos hlong β
        rw [max_eq_right hr] at hh
        have hw := endpoint_weight_bound hb hnpos.le (show (0 : ℝ) ∈ Icc 0 gapMax by constructor <;> positivity) hr
        rw [show b + criticalExponent * n - (b + criticalExponent * n - β) = β by ring] at hw
        simp only [sub_zero] at hw
        have hw' : Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) * S31.weight 0 (b + criticalExponent * n - β) ≤
            12 * Real.exp (criticalExponent * b) * Real.exp (n - barrier n / 2) := by
          exact hw.trans (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (show n - (b + criticalExponent * n - β) / 2 ≤
              n - barrier n / 2 by linarith)) (by positivity))
        have hh' := hh.trans (mul_le_mul_of_nonneg_left hw' (Real.sqrt_nonneg _))
        have hc : Real.sqrt (2 / Real.pi) * (12 * Real.exp (criticalExponent * b)) ≤
            startConstant b * (1 + Real.sqrt n) := by
          dsimp [startConstant]
          nlinarith [Real.exp_pos (criticalExponent * b),
            mul_nonneg (Real.sqrt_nonneg (2 / Real.pi)) (Real.exp_pos (criticalExponent * b)).le,
            mul_nonneg (startConstant_pos b).le hsn]
        exact hh'.trans (by nlinarith [mul_le_mul_of_nonneg_right hc he])
      · have hh := phiSH_short_bound (b := b) (n := n) (T := T) β
        have ht : Real.sqrt T ≤ 2 * Real.sqrt n := by
          have hh := Real.sqrt_le_sqrt (show T ≤ 4 * n by linarith)
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hh
          norm_num at hh
          exact hh
        have heβ : Real.exp (criticalExponent * β - criticalExponent ^ 2 * n / 2) ≤
            Real.exp (criticalExponent * b) * Real.exp (n - barrier n / 2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have he := congrArg (fun a : ℝ => a * n) criticalExponent_sq
          have hl : 1 ≤ criticalExponent := by nlinarith [criticalExponent_pos, criticalExponent_sq]
          have hm := mul_le_mul_of_nonneg_left hR criticalExponent_pos.le
          have hb := Real.rpow_nonneg hnpos.le (1 / 8 : ℝ)
          have hbmul := mul_nonneg (show 0 ≤ criticalExponent - 1 / 2 by linarith) hb
          nlinarith
        have hh' := hh.trans (mul_le_mul ht heβ (Real.exp_pos _).le (by positivity))
        have hc : 2 * Real.sqrt n * Real.exp (criticalExponent * b) ≤ startConstant b * (1 + Real.sqrt n) := by
          nlinarith [startConstant_ge b, Real.exp_pos (criticalExponent * b),
            mul_le_mul_of_nonneg_right (startConstant_ge b) hsn]
        exact hh'.trans (by nlinarith [mul_le_mul_of_nonneg_right hc he])
    · rw [phiSH, S32.Kernel.phiSH, brownGood_null hT (lt_of_not_ge hR), ENNReal.toReal_zero, mul_zero]
      exact mul_nonneg (mul_nonneg (startConstant_pos b).le (by positivity)) he

lemma density_nonneg {U : Window} {b n T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnT : n ≤ T) {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℝ) :
    0 ≤ density b n k T h x := by
  cases k with
  | none => exact (goodSHDensity_bounds hb hT hnT h x).1
  | some δ => exact (goodDensity_bounds hb hT hnT (hk δ rfl) h x).1

lemma density_start_mono {U : Window} {b n u T : ℝ} (hb : 0 ≤ b) (hT : 0 ≤ T)
    (hnu : n ≤ u) (huT : u ≤ T) {k : Option ℝ} (hk : KindOK k) (h : Fld U) (x : ℝ) :
    density b n k T h x ≤ density b u k T h x := by
  have hsub : goodEvent b n T h x → goodEvent b u T h x :=
    fun hg s hs => hg s ⟨hnu.trans hs.1, hs.2⟩
  by_cases hg : goodEvent b n T h x
  · cases k <;> simp [density, S32.Kernel.density, goodDensity, S32.Kernel.goodDensity, goodSHDensity, S32.Kernel.goodSHDensity, hg, hsub hg]
  · have hz : density b n k T h x = 0 := by
      cases k <;> simp [density, S32.Kernel.density, goodDensity, S32.Kernel.goodDensity, goodSHDensity, S32.Kernel.goodSHDensity, hg]
    rw [hz]
    exact density_nonneg hb hT huT hk h x

lemma suppression_time_bound {T u : ℝ} (hT : 1 ≤ T) (hTu : T ≤ u) :
    Real.exp (T - barrier T / 2) ≤ Real.exp (u - barrier u / 4) := by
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

end CriticalFK.P57.Boundary
