import CriticalFK.P75CriticalIntegral
import CriticalFK.P70Units
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Elementary bounds for the critical spectral density `D(u)=2u log((1+√(1-u²))/u)`
against powers which decay like `exp (-iu/8)`. -/
noncomputable section
open Real MeasureTheory Set
open scoped Topology
namespace CriticalFK.P82
open S03

abbrev D : ℝ → ℝ := F10.diskDensity

/-- The two geometric ratios: `b` for the disk, `a` for the outer ring. -/
def b (u : ℝ) : ℝ := 1 - π*u/2
def a (u : ℝ) : ℝ := (1 + π*u/2)⁻¹

lemma f_eq (h : CriticalFK.S03.U3_endpoint) (p : ℕ) :
    f p = ∫ u in (0:ℝ)..1, D u * b u ^ p := by
  rw [P75.critical_integral_formula_of h p, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro u hu
  have h1 : 1 + sqrt (1-u^2) ≠ 0 := by positivity
  simp only [D, F10.diskDensity, F10.diskLogKernel, b]
  rw [log_div h1 hu.1.ne']
  ring

lemma D_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ D u := F10.diskDensity_nonneg hu

lemma D_le {u M : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hM : 0 < M) :
    D u ≤ 2*log (2*M)*u + 2/M := by
  rcases hu.1.eq_or_lt with h0 | h0
  · simp only [← h0, D, F10.diskDensity]
    have : 0 < 2/M := by positivity
    simpa using this.le
  · have hs : sqrt (1-u^2) ≤ 1 := by
      rw [sqrt_le_one]; nlinarith [sq_nonneg u]
    have h1 : log (1+sqrt (1-u^2)) ≤ log 2 := log_le_log (by positivity) (by linarith)
    have h2 : log (1/(M*u)) ≤ 1/(M*u) := (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h3 : log (1/(M*u)) = -log M - log u := by
      rw [one_div, log_inv, log_mul hM.ne' h0.ne']; ring
    have h4 : F10.diskLogKernel u ≤ log (2*M) + 1/(M*u) := by
      unfold F10.diskLogKernel
      rw [log_mul two_ne_zero hM.ne']
      linarith
    calc D u ≤ 2*u*(log (2*M) + 1/(M*u)) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by field_simp

lemma exp_moment (k : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ u in (0:ℝ)..1, u^k*exp (-(r*u))) ≤ (k.factorial:ℝ)*(1/r)^(k+1) := by
  have hi : IntegrableOn (fun u : ℝ => u^k*exp (-(r*u))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (k:ℝ)) (b := r)
      (by have : (0:ℝ) ≤ k := k.cast_nonneg
          linarith) one_pos hr
    simpa using h
  have he : (∫ u in Ioi (0:ℝ), u^k*exp (-(r*u))) = (k.factorial:ℝ)*(1/r)^(k+1) := by
    have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k:ℝ)+1) (r := r) (by positivity) hr
    rw [Gamma_nat_eq_factorial] at h
    rw [mul_comm]
    have h2 : (1/r)^((k:ℝ)+1) = (1/r)^(k+1) := by
      rw [← rpow_natCast]; push_cast; rfl
    rw [← h2, ← h]
    simp
  rw [← he, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_mono_set hi
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (pow_nonneg (le_of_lt hu) _) (exp_pos _).le
  · exact (Ioc_subset_Ioi_self).eventuallyLE

def K (k : ℕ) : ℝ := 2*8^(k+2)*((k+1).factorial:ℝ) + 2*8^(k+1)*(k.factorial:ℝ)

lemma K_pos (k : ℕ) : 0 < K k := by unfold K; positivity

lemma one_le_log {i : ℕ} (hi : 2 ≤ i) : 1 ≤ log (2*(i:ℝ)) := by
  have h : (2:ℝ) ≤ i := by exact_mod_cast hi
  rw [le_log_iff_exp_le (by positivity)]
  linarith [exp_one_lt_d9]

/-- The spectral integral with `k` extra powers of `u` is `O(log i/i^(k+2))`. -/
lemma density_moment (k : ℕ) {i : ℕ} (hi : 2 ≤ i) :
    (∫ u in (0:ℝ)..1, D u*(u^k*exp (-((i:ℝ)/8*u)))) ≤ K k*log (2*(i:ℝ))/(i:ℝ)^(k+2) := by
  have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  have hl := one_le_log hi
  have hr : (0:ℝ) < (i:ℝ)/8 := by positivity
  have hD : Continuous D := F10.diskDensity_continuous
  have h1 := exp_moment (k+1) hr
  have h2 := exp_moment k hr
  calc (∫ u in (0:ℝ)..1, D u*(u^k*exp (-((i:ℝ)/8*u))))
      ≤ ∫ u in (0:ℝ)..1, (2*log (2*(i:ℝ))*(u^(k+1)*exp (-((i:ℝ)/8*u))) +
          2/(i:ℝ)*(u^k*exp (-((i:ℝ)/8*u)))) := by
        apply intervalIntegral.integral_mono_on zero_le_one
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · intro u hu
          have h := mul_le_mul_of_nonneg_right (D_le hu hi0)
            (mul_nonneg (pow_nonneg hu.1 k) (exp_pos (-((i:ℝ)/8*u))).le)
          refine h.trans (le_of_eq ?_)
          ring
    _ = 2*log (2*(i:ℝ))*(∫ u in (0:ℝ)..1, u^(k+1)*exp (-((i:ℝ)/8*u))) +
          2/(i:ℝ)*(∫ u in (0:ℝ)..1, u^k*exp (-((i:ℝ)/8*u))) := by
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
        · exact (by fun_prop : Continuous _).intervalIntegrable _ _
    _ ≤ 2*log (2*(i:ℝ))*(((k+1).factorial:ℝ)*(1/((i:ℝ)/8))^(k+1+1)) +
          2/(i:ℝ)*((k.factorial:ℝ)*(1/((i:ℝ)/8))^(k+1)) := by gcongr
    _ = (2*8^(k+2)*((k+1).factorial:ℝ)*log (2*(i:ℝ)) + 2*8^(k+1)*(k.factorial:ℝ))/(i:ℝ)^(k+2) := by
        rw [one_div_div, div_pow, div_pow]
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        unfold K
        have h3 : 0 ≤ 2*8^(k+1)*(k.factorial:ℝ) := by positivity
        nlinarith

lemma b_abs {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |b u| ≤ 1 - u/4 := by
  unfold b
  rw [abs_le]
  constructor <;> nlinarith [hu.1, hu.2, pi_gt_three, pi_lt_d2]

lemma a_nonneg {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ a u := by
  have := hu.1
  unfold a; positivity

lemma a_abs {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |a u| ≤ 1 - u/4 := by
  rw [abs_of_nonneg (a_nonneg hu), a, inv_le_iff_one_le_mul₀ (by have := hu.1; positivity)]
  nlinarith [hu.1, hu.2, pi_gt_three, mul_nonneg hu.1 (sub_nonneg.2 hu.2),
    mul_nonneg pi_pos.le (mul_nonneg hu.1 (sub_nonneg.2 hu.2)),
    mul_nonneg (sub_nonneg.2 pi_gt_three.le) hu.1]

lemma a_sub_b {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : |a u - b u| ≤ 4*u^2 := by
  have h0 : 0 ≤ π*u/2 := by have := hu.1; positivity
  have he : a u - b u = (π*u/2)^2/(1+π*u/2) := by
    unfold a b
    generalize π*u/2 = y at h0 ⊢
    field_simp
    ring
  rw [he, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have hp : π^2 ≤ 16 := by nlinarith [pi_pos, pi_lt_four]
  have h1 : (π*u/2)^2 ≤ 4*u^2 := by nlinarith [mul_le_mul_of_nonneg_right hp (sq_nonneg u)]
  nlinarith [mul_nonneg (sq_nonneg u) h0]

lemma q_pow {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) {i n : ℕ} (h : (i:ℝ) ≤ 2*n) :
    (1-u/4)^n ≤ exp (-((i:ℝ)/8*u)) := by
  have h1 : 1-u/4 ≤ exp (-(u/4)) := by linarith [add_one_le_exp (-(u/4))]
  have h0 : 0 ≤ 1-u/4 := by linarith [hu.2]
  refine (pow_le_pow_left₀ h0 h1 n).trans ?_
  rw [← exp_nat_mul]
  apply exp_le_exp.2
  nlinarith [mul_le_mul_of_nonneg_right h hu.1]

end CriticalFK.P82
