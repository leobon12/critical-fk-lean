import CriticalFK.P75DensityModulus

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma diskDensity_eq_unit {x : ℝ} (hx : 0 ≤ x) :
    F10.diskDensity x = 2*criticalUnitDensity (x^2) := by
  simp [criticalUnitDensity, sqrt_sq hx, F10.diskDensity, mul_assoc]

lemma diskDensity_modulus {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |F10.diskDensity x-F10.diskDensity y| ≤ 20*sqrt (sqrt |x-y|) := by
  have hx2 : x^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hx.1,hx.2]⟩
  have hy2 : y^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, by nlinarith [hy.1,hy.2]⟩
  have hd : |x^2-y^2| ≤ 16*|x-y| := by
    rw [show x^2-y^2 = (x-y)*(x+y) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hx.1 hy.1)]
    nlinarith [abs_nonneg (x-y), hx.2,hy.2]
  have hh : sqrt (sqrt |x^2-y^2|) ≤ 2*sqrt (sqrt |x-y|) := by
    calc
      _ ≤ sqrt (sqrt (16*|x-y|)) := sqrt_le_sqrt (sqrt_le_sqrt hd)
      _ = _ := by
        rw [sqrt_mul (by norm_num), show (16:ℝ) = 4^2 by norm_num,
          sqrt_sq (by norm_num : (0:ℝ) ≤ 4), sqrt_mul (by norm_num),
          show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [diskDensity_eq_unit hx.1, diskDensity_eq_unit hy.1, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have h := criticalUnitDensity_modulus hx2 hy2
  nlinarith

def zeroDiskDensity (x : ℝ) : ℝ := F10.diskDensity (max (min x 1) 0)

lemma zeroDiskDensity_continuous : Continuous zeroDiskDensity :=
  F10.diskDensity_continuous.comp (by fun_prop)

lemma zeroDiskDensity_eq {x : ℝ} (hx : x ∈ Icc 0 1) :
    zeroDiskDensity x = F10.diskDensity x := by
  simp [zeroDiskDensity, min_eq_left hx.2, max_eq_left hx.1]

lemma zeroDiskDensity_endpoints : zeroDiskDensity 0 = 0 ∧ zeroDiskDensity 1 = 0 := by
  simp [zeroDiskDensity,F10.diskDensity,F10.diskLogKernel]

lemma zeroDiskDensity_support : Function.support zeroDiskDensity ⊆ Icc 0 1 := by
  intro x hx
  by_contra h
  rw [mem_Icc, not_and_or] at h
  rcases h with h | h
  · have hle : min x 1 ≤ 0 := (min_le_left x 1).trans (le_of_not_ge h)
    simp [Function.mem_support, zeroDiskDensity, max_eq_right hle, F10.diskDensity] at hx
  · have hle : 1 ≤ x := le_of_not_ge h
    simp [Function.mem_support, zeroDiskDensity, min_eq_right hle,
      F10.diskDensity,F10.diskLogKernel] at hx

lemma zeroDiskDensity_integrable : Integrable zeroDiskDensity :=
  zeroDiskDensity_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc zeroDiskDensity_support)

lemma zeroDiskDensity_modulus (x y : ℝ) :
    |zeroDiskDensity x-zeroDiskDensity y| ≤ 20*sqrt (sqrt |x-y|) := by
  have hm (z : ℝ) : max (min z 1) 0 ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hl : |max (min x 1) 0-max (min y 1) 0| ≤ |x-y| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-y))] using
      abs_min_sub_min_le_max x 1 y 1
  exact (diskDensity_modulus (hm x) (hm y)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt hl)) (by norm_num))

lemma zeroDiskDensity_ne_zero_mem {x : ℝ} (hx : zeroDiskDensity x ≠ 0) : x ∈ Ioo 0 1 := by
  have h := zeroDiskDensity_support hx
  exact ⟨lt_of_le_of_ne h.1 (fun he => hx (he ▸ zeroDiskDensity_endpoints.1)),
    lt_of_le_of_ne h.2 (fun he => hx (he.symm ▸ zeroDiskDensity_endpoints.2))⟩

end CriticalFK.P75
