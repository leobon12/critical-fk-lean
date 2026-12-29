import CriticalFK.P45Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P45
open S31 MoT.S04L1

lemma kernel_eq_gaussian {t : ℝ} (ht : 0 ≤ t) (m x : ℝ) :
    gKer 1 t (x - m) = gaussianPDFReal m t.toNNReal x := by
  simp [gKer, gaussianPDFReal, Real.coe_toNNReal _ ht]

lemma integrable_kernel {t : ℝ} (ht : 0 ≤ t) (m : ℝ) :
    Integrable (fun x => gKer 1 t (x - m)) := by
  simpa only [kernel_eq_gaussian ht] using integrable_gaussianPDFReal m t.toNNReal

lemma integral_kernel {t : ℝ} (ht : 0 < t) (m : ℝ) :
    (∫ x, gKer 1 t (x - m)) = 1 := by
  simpa only [kernel_eq_gaussian ht.le] using
    integral_gaussianPDFReal_eq_one m (Real.toNNReal_pos.mpr ht).ne'

lemma kernel_le (t x : ℝ) (ht : 0 ≤ t) :
    gKer 1 t x ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ := by
  simp only [gKer, one_mul]
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))

lemma setIntegral_Ioi_sub (f : ℝ → ℝ) (m : ℝ) :
    (∫ x in Ioi (0 : ℝ), f (x - m)) = ∫ x in Ioi (-m), f x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  calc
    (∫ x, (Ioi (0 : ℝ)).indicator (fun x => f (x - m)) x) =
        ∫ x, (Ioi (-m)).indicator f (x - m) := by
      congr 1
      ext x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx), indicator_of_mem (show x - m ∈ Ioi (-m) by
          simp only [mem_Ioi]; linarith)]
      · rw [indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx), indicator_of_notMem (show x - m ∉ Ioi (-m) by
          simp only [mem_Ioi]; linarith)]
    _ = _ := integral_sub_right_eq_self _ m

lemma killed_split {t : ℝ} (ht : 0 < t) (δ R y : ℝ) :
    pKill 1 δ t R y = gKer 1 t (y - (R + δ * t)) -
      Real.exp (-2 * δ * R) * gKer 1 t (y - (-R + δ * t)) := by
  unfold pKill gKer
  simp only [one_mul, mul_one, div_one]
  rw [mul_sub]
  have h1 : Real.exp (δ * (y - R) - δ ^ 2 * t / 2) *
      ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y - R) ^ 2 / (2 * t))) =
      (Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y - (R + δ * t)) ^ 2 / (2 * t)) := by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    field_simp
    <;> ring
  have h2 : Real.exp (δ * (y - R) - δ ^ 2 * t / 2) *
      ((Real.sqrt (2 * Real.pi * t))⁻¹ * Real.exp (-(y + R) ^ 2 / (2 * t))) =
      Real.exp (-2 * δ * R) * ((Real.sqrt (2 * Real.pi * t))⁻¹ *
        Real.exp (-(y - (-R + δ * t)) ^ 2 / (2 * t))) := by
    rw [mul_left_comm, mul_left_comm (Real.exp (-2 * δ * R)), ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    field_simp
    <;> ring
  rw [h1, h2]

lemma killed_integrable {t : ℝ} (ht : 0 < t) (δ R : ℝ) :
    Integrable (pKill 1 δ t R) := by
  change Integrable (fun y => pKill 1 δ t R y)
  simp_rw [killed_split ht]
  exact (integrable_kernel ht.le _).sub ((integrable_kernel ht.le _).const_mul _)

lemma survival_integral (h : S31.B2_KilledDensity) {δ t R : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hR : 0 < R) :
    (brownLaw (brownAlive δ 0 t R)).toReal = ∫ y in Ioi (0 : ℝ), pKill 1 δ t R y := by
  have hmass := congrArg (fun μ : Measure ℝ => μ univ) (h δ hδ t ht R hR).1
  rw [Measure.map_apply (measurable_rho δ 0 R t) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
    setLIntegral_univ] at hmass
  rw [hmass]
  symm
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => (h δ hδ t ht R hR).2 y hy |>.1)
    ((measurable_pKill 1 δ t R).aestronglyMeasurable)

lemma survival_formula (h : S31.B2_KilledDensity) {δ t R : ℝ}
    (hδ : δ ∈ Icc (0 : ℝ) 1) (ht : 0 < t) (hR : 0 < R) :
    (brownLaw (brownAlive δ 0 t R)).toReal =
      (∫ x in (-(R + δ * t))..(-(-R + δ * t)), gKer 1 t x) +
      (1 - Real.exp (-2 * δ * R)) *
        ∫ x in Ioi (-(-R + δ * t)), gKer 1 t x := by
  rw [survival_integral h hδ ht hR]
  simp_rw [killed_split ht]
  rw [integral_sub (integrable_kernel ht.le _).integrableOn
    ((integrable_kernel ht.le _).const_mul _).integrableOn,
    integral_const_mul, setIntegral_Ioi_sub, setIntegral_Ioi_sub]
  have hi : Integrable (gKer 1 t) := by simpa using integrable_kernel ht.le 0
  have hd := intervalIntegral.integral_Ioi_sub_Ioi
    (a := -(R + δ * t)) (b := -(-R + δ * t)) hi.integrableOn (by linarith)
  linarith

end CriticalFK.P45
