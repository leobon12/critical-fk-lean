import CriticalFK.F10DiskFixedPoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp

/-! Elementary normalization of the critical spectral-density candidate from
Da Silva–Hu–Powell–Wong. Identification with `diskCoeff` is a separate theorem. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

def diskLogKernel (u : ℝ) : ℝ :=
  Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.log u

def diskDensity (u : ℝ) : ℝ := 2 * u * diskLogKernel u

def criticalMoment (p : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, diskDensity u * (1 - (Real.pi / 2) * u) ^ p

theorem diskLogKernel_nonneg {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    0 ≤ diskLogKernel u := by
  have h₁ : 0 ≤ Real.log (1 + Real.sqrt (1 - u ^ 2)) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg (1 - u ^ 2)])
  have h₂ : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  unfold diskLogKernel
  linarith

theorem continuous_u_diskLogKernel : Continuous (fun u : ℝ => u * diskLogKernel u) := by
  have h : Continuous (fun u : ℝ => Real.log (1 + Real.sqrt (1 - u ^ 2))) := by
    apply Continuous.log
    · fun_prop
    · intro u
      linarith [Real.sqrt_nonneg (1 - u ^ 2)]
  convert (continuous_id.mul h).sub Real.continuous_mul_log using 1
  funext u
  simp [diskLogKernel, mul_sub]

theorem diskDensity_continuous : Continuous diskDensity := by
  unfold diskDensity
  convert! continuous_u_diskLogKernel.const_mul 2 using 1
  funext u
  ring

theorem diskDensity_nonneg {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ diskDensity u := by
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · simp [← hu0, diskDensity]
  · exact mul_nonneg (by positivity) (diskLogKernel_nonneg hu0 hu.2)

theorem diskLogKernel_intervalIntegrable : IntervalIntegrable diskLogKernel volume 0 1 := by
  have h : Continuous (fun u : ℝ => Real.log (1 + Real.sqrt (1 - u ^ 2))) := by
    apply Continuous.log
    · fun_prop
    · intro u
      linarith [Real.sqrt_nonneg (1 - u ^ 2)]
  exact (h.intervalIntegrable 0 1).sub intervalIntegral.intervalIntegrable_log'

theorem hasDerivAt_disk_sqrt {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1 - u ^ 2))
      (-u / Real.sqrt (1 - u ^ 2)) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith
  convert! (((hasDerivAt_id u).pow 2).const_sub 1).sqrt hpos.ne' using 1 <;> simp
  ring

theorem hasDerivAt_diskLogKernel {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt diskLogKernel (-1 / (u * Real.sqrt (1 - u ^ 2))) u := by
  have hpos : 0 < 1 - u ^ 2 := by nlinarith
  have hspos : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr hpos
  have hlog : 1 + Real.sqrt (1 - u ^ 2) ≠ 0 := by linarith
  have h := ((hasDerivAt_disk_sqrt hu hu1).const_add 1).log hlog
  have h' := h.sub (Real.hasDerivAt_log hu.ne')
  convert! h' using 1
  field_simp
  nlinarith [Real.sq_sqrt hpos.le]

theorem hasDerivAt_u_diskLogKernel {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u : ℝ => u * diskLogKernel u)
      (diskLogKernel u - (Real.sqrt (1 - u ^ 2))⁻¹) u := by
  convert! (hasDerivAt_id u).mul (hasDerivAt_diskLogKernel hu hu1) using 1 <;> simp
  field_simp
  ring

theorem diskLogKernel_integral : (∫ u in (0 : ℝ)..1, diskLogKernel u) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun u => u * diskLogKernel u + Real.arcsin u
  have hcont : Continuous F := continuous_u_diskLogKernel.add Real.continuous_arcsin
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (diskLogKernel u) u := by
    intro u hu
    have h := (hasDerivAt_u_diskLogKernel hu.1 hu.2).add
      (Real.hasDerivAt_arcsin (by linarith [hu.1]) (ne_of_lt hu.2))
    convert! h using 1 <;> simp [F]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hcont.continuousOn hd diskLogKernel_intervalIntegrable]
  simp [F, diskLogKernel]

theorem diskDensity_integral : (∫ u in (0 : ℝ)..1, diskDensity u) = 1 := by
  let F : ℝ → ℝ := fun u => u * (u * diskLogKernel u) - Real.sqrt (1 - u ^ 2)
  have hcont : Continuous F := (continuous_id.mul continuous_u_diskLogKernel).sub (by fun_prop)
  have hd : ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt F (diskDensity u) u := by
    intro u hu
    have h := ((hasDerivAt_id u).mul (hasDerivAt_u_diskLogKernel hu.1 hu.2)).sub
      (hasDerivAt_disk_sqrt hu.1 hu.2)
    convert! h using 1
    simp [diskDensity, div_eq_mul_inv]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    hcont.continuousOn hd (diskDensity_continuous.intervalIntegrable 0 1)]
  simp [F, diskLogKernel]

theorem criticalMoment_zero : criticalMoment 0 = 1 := by
  simpa [criticalMoment] using diskDensity_integral

end CriticalFK.F10
