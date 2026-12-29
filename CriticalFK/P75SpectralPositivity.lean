import CriticalFK.P75SpectralMass
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

noncomputable section
open Real MeasureTheory Set
open scoped Topology
namespace CriticalFK.P75
open F10

def spectralPrimitive (a : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  2 / (a^2 * (n+1) * (n+2)) *
    (1 - (1-a*u)^(n+1) * (1+(n+1)*a*u))

@[simp] lemma spectralPrimitive_zero (a : ℝ) (n : ℕ) :
    spectralPrimitive a n 0 = 0 := by simp [spectralPrimitive]

lemma spectralPrimitive_hasDerivAt {a : ℝ} (ha : a ≠ 0) (n : ℕ) (u : ℝ) :
    HasDerivAt (spectralPrimitive a n) (2*u*(1-a*u)^n) u := by
  have hb := ((hasDerivAt_id u).const_mul a).const_sub 1
  have hc' : HasDerivAt (fun u : ℝ => 1+((n:ℝ)+1)*a*u) (((n:ℝ)+1)*a) u := by
    convert! ((hasDerivAt_id u).const_mul (((n:ℝ)+1)*a)).const_add 1 using 1 <;> ring
  have h := (((hb.pow (n+1)).mul hc').const_sub 1).const_mul
    (2/(a^2*((n:ℝ)+1)*(n+2)))
  simp only [Pi.pow_apply, Pi.mul_apply, id_eq] at h
  convert! h using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
  field_simp
  <;> ring

lemma spectralPrimitive_quotient_continuous {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    Continuous (fun u => spectralPrimitive a n u / u) := by
  have he : (fun u => spectralPrimitive a n u / u) = dslope (spectralPrimitive a n) 0 := by
    funext u
    by_cases hu : u = 0
    · subst u
      simp [dslope_same, (spectralPrimitive_hasDerivAt ha n 0).deriv]
    · rw [dslope_of_ne _ hu]
      simp [slope, div_eq_mul_inv, mul_comm]
  rw [he, continuous_iff_continuousAt]
  intro u
  by_cases hu : u = 0
  · subst u
    exact continuousAt_dslope_same.mpr (spectralPrimitive_hasDerivAt ha n 0).differentiableAt
  · exact (continuousAt_dslope_of_ne hu).mpr
      (spectralPrimitive_hasDerivAt ha n u).continuousAt

lemma spectralPrimitive_integrable {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    IntervalIntegrable
      (fun u => spectralPrimitive a n u / u / sqrt (1-u^2)) volume 0 1 := by
  have hi : IntervalIntegrable (fun u : ℝ => (sqrt (1-u^2))⁻¹) volume 0 1 :=
    by
      simpa only [sqrt_inv] using
        Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.mono_set
          (show uIcc (0:ℝ) 1 ⊆ uIcc (-1:ℝ) 1 by
            norm_num only [uIcc_of_le, zero_le_one, show (-1:ℝ) ≤ 1 by norm_num]
            exact Icc_subset_Icc (by norm_num) le_rfl)
  simpa only [div_eq_mul_inv] using
    hi.continuousOn_mul (spectralPrimitive_quotient_continuous ha n).continuousOn

/-- Integration by parts keeps the negative spectral interval in the moment. -/
lemma spectralMoment_primitive {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    spectralMoment a n =
      ∫ u in (0:ℝ)..1, spectralPrimitive a n u / u / sqrt (1-u^2) := by
  let H : ℝ → ℝ := fun u => (spectralPrimitive a n u / u) * (u*diskLogKernel u)
  have hcont : Continuous H :=
    (spectralPrimitive_quotient_continuous ha n).mul continuous_u_diskLogKernel
  have hi : IntervalIntegrable (fun u => diskDensity u*(1-a*u)^n) volume 0 1 :=
    (diskDensity_continuous.mul (by fun_prop)).intervalIntegrable _ _
  have hd : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt H
      (diskDensity u*(1-a*u)^n - spectralPrimitive a n u/u/sqrt (1-u^2)) u := by
    intro u hu
    have he : H = fun u => spectralPrimitive a n u * diskLogKernel u := by
      funext v
      by_cases hv : v = 0
      · simp [H, hv]
      · dsimp [H]; field_simp
    rw [he]
    convert! (spectralPrimitive_hasDerivAt ha n u).mul
      (hasDerivAt_diskLogKernel hu.1 hu.2) using 1
    dsimp [diskDensity]
    field_simp
    <;> ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hd (hi.sub (spectralPrimitive_integrable ha n))
  rw [intervalIntegral.integral_sub hi (spectralPrimitive_integrable ha n)] at he
  have hend : H 1 - H 0 = 0 := by simp [H, diskLogKernel]
  rw [hend] at he
  exact sub_eq_zero.mp he

lemma geometric_linear_lt_one {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (n : ℕ) :
    (1-t)^(n+1) * (1+((n:ℝ)+1)*t) < 1 := by
  induction n with
  | zero => norm_num; nlinarith [sq_pos_of_pos ht]
  | succ n ih =>
    have hp := pow_nonneg (sub_nonneg.mpr ht1) (n+1)
    have hstep : (1-t)^(n+1+1)*(1+((n:ℝ)+2)*t) ≤
        (1-t)^(n+1)*(1+((n:ℝ)+1)*t) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hp (sq_nonneg t),
        mul_nonneg (mul_nonneg hp (sq_nonneg t)) (show 0 ≤ (n:ℝ) by positivity)]
    push_cast
    convert! hstep.trans_lt ih using 1 <;> ring

lemma geometric_linear_tail_lt_one (n : ℕ) :
    (3/5:ℝ)^(n+4) * (1+((n:ℝ)+4)*(8/5)) < 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hp : 0 ≤ (3/5:ℝ)^(n+4) := by positivity
    have hstep : (3/5:ℝ)^(n+4+1)*(1+((n:ℝ)+5)*(8/5)) ≤
        (3/5:ℝ)^(n+4)*(1+((n:ℝ)+4)*(8/5)) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hp (show 0 ≤ (n:ℝ) by positivity)]
    push_cast
    convert! hstep.trans_lt ih using 1 <;> ring

lemma spectralPrimitive_pos {a u : ℝ} (ha : 0 < a) (ha' : a ≤ 8/5)
    {n : ℕ} (hn : 3 ≤ n) (hu : 0 < u) (hu1 : u ≤ 1) :
    0 < spectralPrimitive a n u := by
  apply mul_pos (by positivity : 0 < 2/(a^2*(n+1)*(n+2)))
  apply sub_pos.mpr
  by_cases ht : a*u ≤ 1
  · simpa only [mul_assoc] using geometric_linear_lt_one (mul_pos ha hu) ht n
  · have habs : |1-a*u| ≤ 3/5 := by
      rw [abs_of_neg (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hu1 ha.le]
    have hp : (1-a*u)^(n+1) ≤ (3/5:ℝ)^(n+1) := by
      calc
        _ ≤ |(1-a*u)^(n+1)| := le_abs_self _
        _ = |1-a*u|^(n+1) := abs_pow _ _
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) habs _
    have hfactor : 1+((n:ℝ)+1)*a*u ≤ 1+((n:ℝ)+1)*(8/5) := by
      nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu1 ha.le)
        (show 0 ≤ (n:ℝ)+1 by positivity),
        mul_le_mul_of_nonneg_left ha' (show 0 ≤ (n:ℝ)+1 by positivity)]
    have hle := mul_le_mul hp hfactor (by positivity) (by positivity)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    convert! hle.trans_lt (by convert! geometric_linear_tail_lt_one m using 1 <;> push_cast <;> ring) using 1

theorem spectralMoment_pos_of_three_le {a : ℝ} (ha : 0 < a) (ha' : a ≤ 8/5)
    {n : ℕ} (hn : 3 ≤ n) : 0 < spectralMoment a n := by
  rw [spectralMoment_primitive ha.ne']
  apply intervalIntegral.intervalIntegral_pos_of_pos_on (spectralPrimitive_integrable ha.ne' n)
    _ zero_lt_one
  intro u hu
  exact div_pos (div_pos (spectralPrimitive_pos ha ha' hn hu.1 hu.2.le) hu.1)
    (sqrt_pos.mpr (by nlinarith [hu.1, hu.2]))

lemma integral_arcsine_weight (Q : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, Q u / sqrt (1-u^2)) =
      ∫ t in (0:ℝ)..π/2, Q (sin t) := by
  have h := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (f := sin) (f' := cos)
    (g := fun u => Q u / sqrt (1-u^2)) continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t)
    (by
      intro t ht
      simp only [min_eq_left (by positivity : (0:ℝ) ≤ π/2),
        max_eq_right (by positivity : (0:ℝ) ≤ π/2)] at ht
      exact (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).le)
  rw [sin_zero, sin_pi_div_two] at h
  rw [← h]
  apply intervalIntegral.integral_congr_Ioo_of_le (by positivity)
  intro t ht
  dsimp only [Function.comp_def]
  rw [← cos_eq_sqrt_one_sub_sin_sq (by linarith [ht.1, pi_pos]) ht.2.le]
  exact div_mul_cancel₀ _ (cos_pos_of_mem_Ioo ⟨by linarith [ht.1, pi_pos], ht.2⟩).ne'

lemma spectralPrimitive_one_quotient {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    spectralPrimitive a 1 u / u = u - (2*a/3)*u^2 := by
  by_cases hu : u = 0
  · simp [hu]
  · norm_num [spectralPrimitive]
    field_simp
    <;> ring

theorem spectralMoment_one {a : ℝ} (ha : a ≠ 0) :
    spectralMoment a 1 = 1 - a*π/6 := by
  rw [spectralMoment_primitive ha, integral_arcsine_weight]
  simp_rw [spectralPrimitive_one_quotient ha]
  have hi : IntervalIntegrable (fun t : ℝ => (2*a/3)*sin t^2) volume 0 (π/2) :=
    (by fun_prop : Continuous (fun t : ℝ => (2*a/3)*sin t^2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (continuous_sin.intervalIntegrable _ _) hi,
    intervalIntegral.integral_const_mul, integral_sin, integral_sin_sq]
  simp
  ring

lemma diskDensity_pos {u : ℝ} (hu : 0 < u) (hu1 : u < 1) : 0 < diskDensity u := by
  have hlog : log u < 0 := log_neg hu hu1
  have hother : 0 ≤ log (1+sqrt (1-u^2)) := log_nonneg (by linarith [sqrt_nonneg (1-u^2)])
  unfold diskDensity diskLogKernel
  exact mul_pos (by positivity) (by linarith)

theorem criticalMoment_two_pos : 0 < criticalMoment 2 := by
  apply intervalIntegral.integral_pos zero_lt_one
    (diskDensity_continuous.mul (by fun_prop)).continuousOn
  · intro u hu
    exact mul_nonneg (diskDensity_nonneg ⟨hu.1.le, hu.2⟩) (sq_nonneg _)
  · refine ⟨1/4, by norm_num, ?_⟩
    apply mul_pos (diskDensity_pos (by norm_num) (by norm_num))
    apply sq_pos_of_pos
    nlinarith [pi_lt_four]

/-- Every spectral moment is strictly positive, including odd perimeters. -/
theorem criticalMoment_pos (n : ℕ) : 0 < criticalMoment n := by
  by_cases hn : 3 ≤ n
  · exact spectralMoment_pos_of_three_le (by positivity)
      (by linarith [pi_lt_d2] : π/2 ≤ 8/5) hn
  interval_cases n
  · rw [criticalMoment_zero]; norm_num
  · change 0 < spectralMoment (π/2) 1
    rw [spectralMoment_one (by positivity)]
    nlinarith [pi_pos, pi_lt_d2]
  · exact criticalMoment_two_pos

theorem criticalMoment_ennreal_sum :
    (∑' n, ENNReal.ofReal (criticalMoment n)) = 2 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (criticalMoment_pos n).le)
    criticalMoment_hasSum.summable, criticalMoment_hasSum.tsum_eq]
  norm_num

end CriticalFK.P75
