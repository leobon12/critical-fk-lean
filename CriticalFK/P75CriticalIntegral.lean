import CriticalFK.S03StatementsAnalytic
import CriticalFK.S03StatementsIdentification
import CriticalFK.F10DiskDensity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
open Real MeasureTheory Set
open scoped Topology
namespace CriticalFK.P75

lemma sin_cos_quarter_nonneg {t : ℝ} (ht : t ∈ Icc 0 (π / 2)) :
    0 ≤ sin t ∧ 0 ≤ cos t := by
  exact ⟨sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [pi_pos])),
    cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, pi_pos], ht.2⟩⟩

/-- An elementary primitive avoids a principal-value calculation at criticality. -/
lemma integral_inv_add_sin {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    (∫ t in 0..π / 2, 1 / (u + sin t)) =
      log ((1 + sqrt (1 - u ^ 2)) / u) / sqrt (1 - u ^ 2) := by
  let s := sqrt (1 - u ^ 2)
  have hs : 0 < s := sqrt_pos.mpr (by nlinarith)
  have hs2 : s ^ 2 = 1 - u ^ 2 := sq_sqrt (by nlinarith)
  let A : ℝ → ℝ := fun t => 1 + u * sin t + s * cos t
  let B : ℝ → ℝ := fun t => u + sin t
  have hA : ∀ t ∈ Icc 0 (π / 2), 0 < A t := by
    intro t ht
    obtain ⟨hsi, hco⟩ := sin_cos_quarter_nonneg ht
    dsimp [A]
    positivity
  have hB : ∀ t ∈ Icc 0 (π / 2), 0 < B t := by
    intro t ht
    exact add_pos_of_pos_of_nonneg hu (sin_cos_quarter_nonneg ht).1
  let H : ℝ → ℝ := fun t => -(log (A t) - log (B t)) / s
  have hcont : ContinuousOn H (Icc 0 (π / 2)) := by
    apply ContinuousOn.div_const
    apply ContinuousOn.neg
    apply ContinuousOn.sub
    · exact (by fun_prop : Continuous A).continuousOn.log (fun t ht => (hA t ht).ne')
    · exact (by fun_prop : Continuous B).continuousOn.log (fun t ht => (hB t ht).ne')
  have hd : ∀ t ∈ Ioo 0 (π / 2), HasDerivAt H (1 / (u + sin t)) t := by
    intro t ht
    have ht' : t ∈ Icc 0 (π / 2) := ⟨ht.1.le, ht.2.le⟩
    have hdA : HasDerivAt A (u * cos t - s * sin t) t := by
      convert! (((hasDerivAt_sin t).const_mul u).const_add 1).add
        ((hasDerivAt_cos t).const_mul s) using 1 <;> ring
    have hdB : HasDerivAt B (cos t) t := (hasDerivAt_sin t).const_add u
    have h := (((hdA.log (hA t ht').ne').sub (hdB.log (hB t ht').ne')).neg).div_const s
    convert! h using 1
    have hAB : (u * cos t - s * sin t) * B t - cos t * A t = -s * A t := by
      dsimp [A, B]
      nlinarith only [congrArg (fun x : ℝ => x * cos t) hs2,
        congrArg (fun x : ℝ => s * x) (sin_sq_add_cos_sq t)]
    have ha := (hA t ht').ne'
    have hb := (hB t ht').ne'
    change 1 / B t = _
    field_simp [ha, hb, hs.ne']
    nlinarith only [hAB]
  have hi : IntervalIntegrable (fun t => 1 / (u + sin t)) volume 0 (π / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)]
    exact continuousOn_const.div (by fun_prop) (fun t ht => (hB t ht).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hcont hd hi]
  change H (π / 2) - H 0 = log ((1 + s) / u) / s
  rw [log_div (by positivity : 1 + s ≠ 0) hu.ne']
  simp [H, A, B]
  ring

lemma critical_arcSqrt {b t : ℝ} (hb : 0 ≤ b) (ht : t ∈ Icc 0 (π / 2)) :
    F03.arcSqrt 0 (b ^ 2) t = b * sin t := by
  simp only [F03.arcSqrt, zero_mul, zero_add, ← mul_pow]
  exact sqrt_sq (mul_nonneg hb (sin_cos_quarter_nonneg ht).1)

lemma critical_inversionDensity {b u : ℝ} (hb : 0 < b) (hu : 0 < u) (hu1 : u < 1) :
    F03.inversionDensity 0 (b ^ 2) ((b * u) ^ 2) =
      b * u / π ^ 2 * log ((1 + sqrt (1 - u ^ 2)) / u) := by
  have hs : 0 < sqrt (1 - u ^ 2) := sqrt_pos.mpr (by nlinarith)
  have hs2 := sq_sqrt (show 0 ≤ 1 - u ^ 2 by nlinarith)
  have hroot : F03.cutRoot 0 (b ^ 2) ((b * u) ^ 2) =
      b ^ 2 * u * sqrt (1 - u ^ 2) := by
    unfold F03.cutRoot
    have he : ((b * u) ^ 2 - 0) * (b ^ 2 - (b * u) ^ 2) =
        (b ^ 2 * u * sqrt (1 - u ^ 2)) ^ 2 := by
      simp only [mul_pow, hs2]
      ring
    rw [he, sqrt_sq (by positivity)]
  have hav : F03.angleAverage (fun t => 1 / (F03.arcSqrt 0 (b ^ 2) t + sqrt ((b*u)^2))) =
      (2 / π) * (1 / b) * (log ((1 + sqrt (1 - u ^ 2)) / u) / sqrt (1 - u ^ 2)) := by
    unfold F03.angleAverage
    rw [show (∫ t in 0..π / 2, 1 / (F03.arcSqrt 0 (b ^ 2) t + sqrt ((b*u)^2))) =
      (1 / b) * ∫ t in 0..π / 2, 1 / (u + sin t) from by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t ht
        dsimp only
        rw [uIcc_of_le (by positivity : (0 : ℝ) ≤ π / 2)] at ht
        rw [critical_arcSqrt hb.le ht, sqrt_sq (by positivity)]
        rw [show b * sin t + b * u = b * (u + sin t) by ring]
        simp [div_eq_mul_inv, mul_comm]]
    rw [integral_inv_add_sin hu hu1]
    ring
  rw [F03.inversionDensity, hroot, hav]
  field_simp

lemma critical_diskMoment {b c : ℝ} (hb : 0 < b) (p : ℕ) :
    F03.diskMoment 0 (b ^ 2) c p = (b ^ 2 / π ^ 2) *
      ∫ u in (0 : ℝ)..1, u * (c - b*u)^p * log ((1+sqrt (1-u^2))/u) := by
  let g : ℝ → ℝ := fun t =>
    (c - sqrt t)^p * F03.inversionDensity 0 (b^2) t / (2*sqrt t)
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0 : ℝ)) (b := 1) (f := fun u => (b*u)^2)
    (f' := fun u => 2*b^2*u) (g := g) (by fun_prop)
    (by
      intro u _
      convert! ((hasDerivAt_id u).const_mul b).pow 2 using 1 <;> simp only [id_eq] <;> ring)
    (by intro u hu; simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
        exact mul_nonneg (by positivity) hu.1.le)
  simp only [mul_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_one] at hsub
  change (∫ t in (0 : ℝ)..b^2, g t) = _
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  dsimp only [g, Function.comp_def]
  rw [critical_inversionDensity hb hu.1 hu.2, sqrt_sq (mul_pos hb hu.1).le]
  field_simp
  <;> ring

lemma normalized_critical_diskMoment (p : ℕ) :
    S03.cStar ^ (-(p : ℤ)) *
      F03.diskMoment 0 ((π*S03.cStar/2)^2) S03.cStar p =
      2 * ∫ u in (0 : ℝ)..1, u*(1-π*u/2)^p*log ((1+sqrt (1-u^2))/u) := by
  have hc : 0 < S03.cStar := by unfold S03.cStar F03.cStar; positivity
  have hc2 : S03.cStar^2 = 8 := by
    exact sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)
  rw [critical_diskMoment (by positivity)]
  have hf : (fun u : ℝ => u * (S03.cStar - π*S03.cStar/2*u)^p *
      log ((1+sqrt (1-u^2))/u)) =
      fun u : ℝ => S03.cStar^p * (u*(1-π*u/2)^p*log ((1+sqrt (1-u^2))/u)) := by
    funext u
    rw [show S03.cStar - π*S03.cStar/2*u = S03.cStar*(1-π*u/2) by ring, mul_pow]
    ring
  rw [hf, intervalIntegral.integral_const_mul]
  have hcoef : (π*S03.cStar/2)^2 / π^2 = 2 := by
    rw [div_pow, mul_pow, hc2]
    field_simp
    <;> ring
  rw [hcoef]
  simp only [zpow_neg, zpow_natCast]
  field_simp
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  ring

/-- The spectral candidate uses the same integral, with the logarithm split
only for endpoint continuity. The negative part of the base is retained. -/
theorem criticalMoment_formula (p : ℕ) :
    F10.criticalMoment p =
      2 * ∫ u in (0 : ℝ)..1, u*(1-π*u/2)^p*log ((1+sqrt (1-u^2))/u) := by
  rw [F10.criticalMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  dsimp only
  rw [log_div (by positivity : 1+sqrt (1-u^2) ≠ 0) hu.1.ne']
  dsimp [F10.diskDensity, F10.diskLogKernel]
  rw [show 1-π/2*u = 1-π*u/2 by ring]
  ring

/-- Only the critical moment clause of the endpoint statement is needed. -/
theorem critical_integral_formula_of (he : CriticalFK.S03.U3_endpoint) :
    CriticalFK.S03.critical_integral_formula := by
  intro p
  rw [S03.f, he.2.2.2.2.2.2.2.1 p]
  exact normalized_critical_diskMoment p

end CriticalFK.P75
