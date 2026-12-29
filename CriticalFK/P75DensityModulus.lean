import CriticalFK.P75EndpointHilbert
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology
namespace CriticalFK.P75

lemma sqrt_sub_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |sqrt x-sqrt y| ≤ sqrt |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  have hs := sqrt_le_sqrt hxy
  rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have hd := sqrt_nonneg (-(x-y))
  have hd2 := sq_sqrt (show 0 ≤ -(x-y) by linarith)
  nlinarith [sq_sqrt hx, sq_sqrt hy, sqrt_nonneg x, sqrt_nonneg y,
    mul_nonneg (sqrt_nonneg x) (sub_nonneg.mpr hs)]

lemma mul_log_abs_bound {x : ℝ} (hx : x ∈ Icc 0 1) :
    |x*log x| ≤ 2*sqrt x := by
  have hs := sqrt_nonneg x
  have hs2 := sq_sqrt hx.1
  have hl := self_sub_one_le_mul_log hs
  rw [abs_of_nonpos (mul_log_nonpos hx.1 hx.2)]
  have he : x*log x = 2*sqrt x*(sqrt x*log (sqrt x)) := by
    rw [log_sqrt hx.1]
    calc
      _ = sqrt x^2*log x := by rw [hs2]
      _ = _ := by ring
  rw [he]
  nlinarith [mul_nonneg hs (sub_nonneg.mpr hl)]

lemma mul_log_modulus {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |x*log x-y*log y| ≤ 3*sqrt |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · subst x
    simpa using (mul_log_abs_bound hy).trans
      (by nlinarith [sqrt_nonneg y] : 2*sqrt y ≤ 3*sqrt y)
  rcases eq_or_lt_of_le hxy with he | he
  · subst y
    simp
  have hy0 := hx0.trans he
  have hd : 0 < y-x := sub_pos.mpr he
  have hd1 : y-x ≤ 1 := by linarith [hy.2, hx.1]
  have hlog : log (y-x) ≤ log y := log_le_log hd (by linarith)
  have hq : 0 ≤ x*log (y/x) := by
    apply mul_nonneg hx.1
    exact log_nonneg ((one_le_div hx0).mpr hxy)
  have hq' : x*log (y/x) ≤ y-x := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy0 hx0)) hx.1
    field_simp at h
    nlinarith
  have heq : x*log x-y*log y = -(y-x)*log y-x*log (y/x) := by
    rw [log_div hy0.ne' hx0.ne']
    ring
  have hsmall : y-x ≤ sqrt (y-x) := by
    nlinarith [sqrt_nonneg (y-x), sq_sqrt hd.le]
  calc
    _ ≤ |-(y-x)*log y| + |x*log (y/x)| := by rw [heq]; exact abs_sub _ _
    _ = -(y-x)*log y+x*log (y/x) := by
      rw [abs_of_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith) (log_nonpos hy.1 hy.2)),
        abs_of_nonneg hq]
    _ ≤ -(y-x)*log (y-x)+(y-x) := by nlinarith [mul_le_mul_of_nonneg_left hlog hd.le]
    _ ≤ 3*sqrt (y-x) := by
      have hb := mul_log_abs_bound ⟨hd.le, hd1⟩
      rw [abs_of_nonpos (mul_log_nonpos hd.le hd1)] at hb
      linarith

lemma log_one_add_modulus {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |log (1+x)-log (1+y)| ≤ |x-y| := by
  wlog hxy : x ≤ y generalizing x y
  · simpa only [abs_sub_comm] using this hy hx (le_of_not_ge hxy)
  have ha : 0 < 1+x := by positivity
  have hb : 0 < 1+y := by positivity
  have hl := log_le_log ha (show 1+x ≤ 1+y by linarith)
  rw [abs_of_nonpos (sub_nonpos.mpr hl), abs_of_nonpos (sub_nonpos.mpr hxy)]
  have h := log_le_sub_one_of_pos (div_pos hb ha)
  rw [log_div hb.ne' ha.ne'] at h
  have hq : (1+y)/(1+x)-1 ≤ y-x := by
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ ha).mpr
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
  linarith

def criticalUnitDensity (x : ℝ) : ℝ := sqrt x*F10.diskLogKernel (sqrt x)

lemma criticalUnitDensity_continuous : Continuous criticalUnitDensity :=
  F10.continuous_u_diskLogKernel.comp continuous_sqrt

lemma criticalUnitDensity_endpoints : criticalUnitDensity 0 = 0 ∧ criticalUnitDensity 1 = 0 := by
  simp [criticalUnitDensity, F10.diskLogKernel]

lemma criticalUnitDensity_modulus {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    |criticalUnitDensity x-criticalUnitDensity y| ≤ 5*sqrt (sqrt |x-y|) := by
  have hxu : sqrt x ∈ Icc (0:ℝ) 1 := ⟨sqrt_nonneg _, (sqrt_le_one).mpr hx.2⟩
  have hyu : sqrt y ∈ Icc (0:ℝ) 1 := ⟨sqrt_nonneg _, (sqrt_le_one).mpr hy.2⟩
  have hxv : sqrt (1-x) ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _, (sqrt_le_one).mpr (by linarith [hx.1])⟩
  have hyv : sqrt (1-y) ∈ Icc (0:ℝ) 1 :=
    ⟨sqrt_nonneg _, (sqrt_le_one).mpr (by linarith [hy.1])⟩
  have hu := sqrt_sub_bound hx.1 hy.1
  have hv : |sqrt (1-x)-sqrt (1-y)| ≤ sqrt |x-y| := by
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm] using
      sqrt_sub_bound (show 0 ≤ 1-x by linarith [hx.2]) (show 0 ≤ 1-y by linarith [hy.2])
  have hlog := (log_one_add_modulus hxv.1 hyv.1).trans hv
  have hl0 : 0 ≤ log (1+sqrt (1-x)) := log_nonneg (by linarith [hxv.1])
  have hl1 : log (1+sqrt (1-x)) ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < 1+sqrt (1-x) by positivity)
    linarith [hxv.2]
  have hprod : |sqrt x*log (1+sqrt (1-x))-sqrt y*log (1+sqrt (1-y))| ≤
      2*sqrt |x-y| := by
    calc
      _ ≤ |sqrt x-sqrt y| * |log (1+sqrt (1-x))| +
          |sqrt y| * |log (1+sqrt (1-x))-log (1+sqrt (1-y))| := by
        have he : sqrt x*log (1+sqrt (1-x))-sqrt y*log (1+sqrt (1-y)) =
            (sqrt x-sqrt y)*log (1+sqrt (1-x)) +
              sqrt y*(log (1+sqrt (1-x))-log (1+sqrt (1-y))) := by ring
        rw [he]
        simpa only [abs_mul] using abs_add_le ((sqrt x-sqrt y)*log (1+sqrt (1-x)))
          (sqrt y*(log (1+sqrt (1-x))-log (1+sqrt (1-y))))
      _ ≤ sqrt |x-y| * 1+1*sqrt |x-y| := by
        rw [abs_of_nonneg hl0, abs_of_nonneg hyu.1]
        gcongr
        exact hyu.2
      _ = _ := by ring
  have hent := (mul_log_modulus hxu hyu).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hu) (by norm_num : (0:ℝ) ≤ 3))
  have hδ : |x-y| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have hsq : sqrt |x-y| ≤ sqrt (sqrt |x-y|) := by
    have hh : sqrt |x-y| ≤ 1 := sqrt_le_one.mpr hδ
    nlinarith [sqrt_nonneg |x-y|, sqrt_nonneg (sqrt |x-y|), sq_sqrt (sqrt_nonneg |x-y|)]
  unfold criticalUnitDensity F10.diskLogKernel
  rw [sq_sqrt hx.1, sq_sqrt hy.1]
  have hb := abs_sub
    (sqrt x*log (1+sqrt (1-x))-sqrt y*log (1+sqrt (1-y)))
    (sqrt x*log (sqrt x)-sqrt y*log (sqrt y))
  have he : sqrt x*(log (1+sqrt (1-x))-log (sqrt x)) -
      sqrt y*(log (1+sqrt (1-y))-log (sqrt y)) =
      (sqrt x*log (1+sqrt (1-x))-sqrt y*log (1+sqrt (1-y)))-
      (sqrt x*log (sqrt x)-sqrt y*log (sqrt y)) := by ring
  rw [he]
  linarith

def zeroExtendedDensity (x : ℝ) : ℝ := criticalUnitDensity (max (min x 1) 0)

lemma zeroExtendedDensity_continuous : Continuous zeroExtendedDensity :=
  criticalUnitDensity_continuous.comp (by fun_prop)

lemma zeroExtendedDensity_eq {x : ℝ} (hx : x ∈ Icc 0 1) :
    zeroExtendedDensity x = criticalUnitDensity x := by
  simp [zeroExtendedDensity, min_eq_left hx.2, max_eq_left hx.1]

lemma zeroExtendedDensity_support : Function.support zeroExtendedDensity ⊆ Icc 0 1 := by
  intro x hx
  by_contra h
  rw [mem_Icc, not_and_or] at h
  rcases h with h | h
  · have hle : min x 1 ≤ 0 := (min_le_left x 1).trans (le_of_not_ge h)
    simp only [Function.mem_support, zeroExtendedDensity, max_eq_right hle,
      criticalUnitDensity_endpoints.1, ne_eq, not_true_eq_false] at hx
  · have hle : 1 ≤ x := le_of_not_ge h
    simp only [Function.mem_support, zeroExtendedDensity, min_eq_right hle,
      max_eq_left zero_le_one, criticalUnitDensity_endpoints.2, ne_eq, not_true_eq_false] at hx

lemma zeroExtendedDensity_integrable : Integrable zeroExtendedDensity := by
  exact zeroExtendedDensity_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc zeroExtendedDensity_support)

lemma zeroExtendedDensity_modulus (x y : ℝ) :
    |zeroExtendedDensity x-zeroExtendedDensity y| ≤ 5*sqrt (sqrt |x-y|) := by
  have hm (z : ℝ) : max (min z 1) 0 ∈ Icc (0:ℝ) 1 := by
    exact ⟨le_max_right _ _, max_le (min_le_right _ _) zero_le_one⟩
  have hl : |max (min x 1) 0-max (min y 1) 0| ≤ |x-y| := by
    apply (abs_max_sub_max_le_abs _ _ _).trans
    have h := abs_min_sub_min_le_max x 1 y 1
    simpa only [sub_self, abs_zero, max_eq_left (abs_nonneg (x-y))] using h
  exact (criticalUnitDensity_modulus (hm x) (hm y)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (sqrt_le_sqrt hl)) (by norm_num))

end CriticalFK.P75
