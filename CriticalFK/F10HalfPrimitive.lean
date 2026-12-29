import CriticalFK.F10SymmetricKernel
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Elementary primitives for the paired Cauchy kernel at exponent one half. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

def halfRootPrimitive (u : ℝ) : ℝ := (1 + u)⁻¹ - Real.log (1 + u)

def halfLowerPrimitive (t : ℝ) : ℝ :=
  halfRootPrimitive (Real.sqrt (1 - t)) - halfRootPrimitive (Real.sqrt (1 + t))

def halfUpperPrimitive (t : ℝ) : ℝ :=
  (2 - Real.sqrt (1 + t)) / t + Real.log (1 + Real.sqrt (1 + t)) - (1 / 2) * Real.log t

theorem halfRootPrimitive_hasDerivAt {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt halfRootPrimitive (-(u + 2) / (1 + u) ^ 2) u := by
  have hne : 1 + u ≠ 0 := by linarith
  convert! (((hasDerivAt_id u).const_add 1).inv hne).sub
    (((hasDerivAt_id u).const_add 1).log hne) using 1
  simp only [id_eq]
  field_simp
  ring

theorem half_remainder_algebra {u : ℝ} (hu : 0 < u) (hu2 : u ^ 2 ≠ 1) :
    (u + 2) / (2 * u * (1 + u) ^ 2) =
      (u⁻¹ - 1 + (u ^ 2 - 1) / 2) / (u ^ 2 - 1) ^ 2 := by
  have h1 : 1 + u ≠ 0 := by linarith
  have h2 : u ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hu2
  field_simp
  ring

theorem halfLowerPrimitive_hasDerivAt {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt halfLowerPrimitive (symmetricBarrierKernel (1 / 2) t / t ^ 2) t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hbp : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.2 (by linarith)
  have hap : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have hbs : (Real.sqrt (1 - t)) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
  have has : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hb := ((hasDerivAt_id t).const_sub 1).sqrt (by change 1 - t ≠ 0; linarith)
  have ha := ((hasDerivAt_id t).const_add 1).sqrt (by change 1 + t ≠ 0; linarith)
  have hd := ((halfRootPrimitive_hasDerivAt hbp.le).comp t hb).sub
    ((halfRootPrimitive_hasDerivAt hap.le).comp t ha)
  have hba := half_remainder_algebra hbp (by linarith)
  have haa := half_remainder_algebra hap (by linarith)
  rw [hbs] at hba
  rw [has] at haa
  have heq : (-(Real.sqrt (1 - t) + 2) / (1 + Real.sqrt (1 - t)) ^ 2) *
        (-1 / (2 * Real.sqrt (1 - t))) -
      (-(Real.sqrt (1 + t) + 2) / (1 + Real.sqrt (1 + t)) ^ 2) *
        (1 / (2 * Real.sqrt (1 + t))) =
      symmetricBarrierKernel (1 / 2) t / t ^ 2 := by
    calc
      _ = (Real.sqrt (1 - t) + 2) / (2 * Real.sqrt (1 - t) * (1 + Real.sqrt (1 - t)) ^ 2) +
          (Real.sqrt (1 + t) + 2) / (2 * Real.sqrt (1 + t) * (1 + Real.sqrt (1 + t)) ^ 2) := by
        have hmne : 1 + Real.sqrt (1 - t) ≠ 0 := by positivity
        have hpne : 1 + Real.sqrt (1 + t) ≠ 0 := by positivity
        field_simp
        ring
      _ = _ := by
        rw [hba, haa]
        simp only [symmetricBarrierKernel, if_pos ht1, Real.rpow_neg (by linarith : 0 ≤ 1 + t),
          Real.rpow_neg (by linarith : 0 ≤ 1 - t), ← Real.sqrt_eq_rpow]
        have hsub : 1 - t - 1 = -t := by ring
        have hadd : 1 + t - 1 = t := by ring
        rw [hsub, hadd, neg_sq]
        ring
  convert! hd using 1
  exact heq.symm

theorem halfLowerPrimitive_continuous : Continuous halfLowerPrimitive := by
  have hc : Continuous (fun t : ℝ => halfRootPrimitive (Real.sqrt t)) := by
    unfold halfRootPrimitive
    apply Continuous.sub
    · exact (continuous_const.add Real.continuous_sqrt).inv₀
        (fun t => by change 1 + Real.sqrt t ≠ 0; have := Real.sqrt_nonneg t; linarith)
    · exact (continuous_const.add Real.continuous_sqrt).log
        (fun t => by change 1 + Real.sqrt t ≠ 0; have := Real.sqrt_nonneg t; linarith)
  exact (hc.comp (continuous_const.sub continuous_id)).sub
    (hc.comp (continuous_const.add continuous_id))

@[simp] theorem halfLowerPrimitive_zero : halfLowerPrimitive 0 = 0 := by
  simp [halfLowerPrimitive]

theorem halfUpperPrimitive_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt halfUpperPrimitive (((1 + t) ^ (-(1 / 2 : ℝ)) - 2) / t ^ 2) t := by
  have ha := ((hasDerivAt_id t).const_add 1).sqrt (by change 1 + t ≠ 0; linarith)
  have hp : 0 < Real.sqrt (1 + t) := Real.sqrt_pos.2 (by linarith)
  have hs : (Real.sqrt (1 + t)) ^ 2 = 1 + t := Real.sq_sqrt (by linarith)
  have hplus : 1 + Real.sqrt (1 + t) ≠ 0 := by positivity
  have hd := ((((ha.const_sub 2).div (hasDerivAt_id t) ht.ne').add
    ((ha.const_add 1).log hplus)).sub ((Real.hasDerivAt_log ht.ne').const_mul (1 / 2)))
  convert! hd using 1
  simp only [id_eq]
  rw [Real.rpow_neg (by linarith : 0 ≤ 1 + t), ← Real.sqrt_eq_rpow]
  field_simp
  nlinarith [hs]

end CriticalFK.F10
