import CriticalFK.P72CoreCoeff
import CriticalFK.P72Trees
import Mathlib.Analysis.SpecificLimits.Normed

/-! The sphere series is the core series at `w T(w)^2`, for every coefficient
sequence satisfying the inclusion-exclusion identity and the convergence bound. -/
noncomputable section
open Filter Set Finset
open scoped Topology
namespace CriticalFK.P72
open S03

theorem bcoef_sum (n : ℕ) (hn : 0 < n) {v : ℂ} (hv : ‖v‖ ≤ 1/50) :
    HasSum (fun j => (bcoef n j : ℂ) * v^j) (((1+3*v)^(2*n))⁻¹) ∧
    HasSum (fun j => ‖(bcoef n j : ℂ) * v^j‖) (((1-3*‖v‖)^(2*n))⁻¹) := by
  have h1 : ‖(-3 : ℂ) * v‖ < 1 := by rw [norm_mul]; norm_num; linarith
  have h2 : ‖3 * ‖v‖‖ < 1 := by rw [Real.norm_of_nonneg (by positivity)]; linarith
  have e : ∀ j, (2*n+j-1).choose j = (j + (2*n-1)).choose (2*n-1) := by
    intro j
    rw [show 2*n+j-1 = j + (2*n-1) by omega, Nat.choose_symm_add]
  have e2 : 2*n-1+1 = 2*n := by omega
  constructor
  · have h := hasSum_choose_mul_geometric_of_norm_lt_one (2*n-1) h1
    rw [e2, one_div, show (1 : ℂ) - -3 * v = 1 + 3*v by ring] at h
    refine h.congr_fun fun j => ?_
    rw [bcoef, e]; push_cast; rw [mul_pow]; ring
  · have h := hasSum_choose_mul_geometric_of_norm_lt_one (2*n-1) h2
    rw [e2, one_div] at h
    refine h.congr_fun fun j => ?_
    rw [bcoef, e, norm_mul, norm_pow, Complex.norm_real, norm_mul, norm_pow, mul_pow]
    norm_num; ring

section
variable {z c : ℕ → ℝ} (hz0 : z 0 = 0) (hz : ∀ n, 0 ≤ z n) (hc : ∀ n, 0 ≤ c n)
  (hs : Summable (fun n => z n * (1/32 : ℝ)^n))
  (hcz : ∀ m, c m = ∑ p ∈ antidiagonal m, z p.1 * bcoef p.1 p.2)
include hz0 hz hs hcz

/-- The inclusion-exclusion identity evaluated near zero. -/
theorem core_near_zero {v : ℂ} (hv : ‖v‖ ≤ 1/50) :
    Summable (fun m => ‖(c m : ℂ) * v^m‖) ∧
    ∑' m, (c m : ℂ) * v^m = ∑' n, (z n : ℂ) * (v / (1+3*v)^2)^n := by
  let f : ℕ × ℕ → ℂ := fun p => (z p.1 : ℂ) * v^p.1 * ((bcoef p.1 p.2 : ℂ) * v^p.2)
  have h0 : ∀ j, f (0, j) = 0 := fun j => by simp [f, hz0]
  have hinner (n : ℕ) : HasSum (fun j => ‖f (n, j)‖) (z n * (‖v‖/(1-3*‖v‖)^2)^n) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [h0, hz0, norm_zero, zero_mul]; exact hasSum_zero
    · have h := (bcoef_sum n hn hv).2.mul_left (z n * ‖v‖^n)
      rw [div_pow, ← pow_mul, div_eq_mul_inv, ← mul_assoc]
      refine h.congr_fun fun j => ?_
      simp only [f, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hz n)]
  have hq : ‖v‖/(1-3*‖v‖)^2 ≤ 1/32 := by
    have hp : 0 < 1-3*‖v‖ := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  have hf : Summable (fun p => ‖f p‖) := by
    rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
    refine ⟨fun n => (hinner n).summable, ?_⟩
    simp only [(hinner _).tsum_eq]
    refine hs.of_nonneg_of_le (fun n => mul_nonneg (hz n) (by positivity)) fun n => ?_
    gcongr; exact hz n
  have hd (m : ℕ) : ∑ p ∈ antidiagonal m, f p = (c m : ℂ) * v^m := by
    rw [hcz, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp]; simp only [f]; push_cast; ring
  constructor
  · have h1 := summable_norm_antidiagonal hf
    simpa only [hd] using h1
  · have h1 := (hasSum_antidiagonal hf.of_norm).tsum_eq
    simp only [hd] at h1
    rw [h1]
    refine tsum_congr fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [h0, hz0]
    · have h := ((bcoef_sum n hn hv).1.mul_left ((z n : ℂ) * v^n)).tsum_eq
      change ∑' j, f (n, j) = _ at h
      rw [h, div_pow, ← pow_mul]; ring

omit hz0 hcz in
theorem z_summable {w : ℂ} (hw : ‖w‖ ≤ 1/32) : Summable (fun n => ‖(z n : ℂ) * w^n‖) := by
  refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hz n)]
  gcongr; exact hz n

/-- Double family indexed by the size of the core and the total size of the trees. -/
def dfam (c : ℕ → ℝ) (w : ℂ) : ℕ × ℕ → ℂ :=
  fun p => (c p.1 : ℂ) * w^p.1 * ((tpow (2*p.1) p.2 : ℂ) * w^p.2)

omit hz0 hz hs hcz in
theorem dfam_diag (c : ℕ → ℝ) (w : ℂ) (N : ℕ) : ∑ p ∈ antidiagonal N, dfam c w p =
    ((∑ p ∈ antidiagonal N, c p.1 * tpow (2*p.1) p.2 : ℝ) : ℂ) * w^N := by
  rw [Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp]; simp only [dfam]; push_cast; ring

omit hz0 hz hs hcz in
theorem dfam_row (c : ℕ → ℝ) {w : ℂ} (hw : ‖w‖ < 1/12) (m : ℕ) :
    ∑' i, dfam c w (m, i) = (c m : ℂ) * (w * treeSeries w^2)^m := by
  simp only [dfam]
  rw [tsum_mul_left, (tpow_sum hw _).2, mul_pow, pow_mul]; ring

omit hz0 hz hs hcz in
include hc in
theorem dfam_norm (w : ℂ) (p : ℕ × ℕ) :
    ‖dfam c w p‖ = c p.1 * tpow (2*p.1) p.2 * ‖w‖^(p.1+p.2) := by
  simp only [dfam, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc _),
    Real.norm_of_nonneg (tpow_nonneg _ _)]
  ring

omit hz0 hz hs hcz in
theorem small_argument {w : ℂ} (hw : ‖w‖ < 1/100) : ‖w * treeSeries w^2‖ ≤ 1/50 := by
  have h1 : ‖treeSeries w‖ ≤ 25/22 := by
    rw [treeSeries_eq]
    have hg := hasSum_geometric_of_lt_one (r := (3/25 : ℝ)) (by norm_num) (by norm_num)
    refine (tsum_of_norm_bounded hg fun n => ?_).trans (by norm_num)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (tcoef_nonneg n)]
    calc tcoef n * ‖w‖^n ≤ 12^n * (1/100)^n := by
          gcongr; exact tcoef_le n
      _ = (3/25)^n := by rw [← mul_pow]; norm_num
  rw [norm_mul, norm_pow]
  calc ‖w‖ * ‖treeSeries w‖^2 ≤ (1/100) * (25/22)^2 := by gcongr
    _ ≤ 1/50 := by norm_num

include hc in
theorem coefficients (N : ℕ) : z N = ∑ p ∈ antidiagonal N, c p.1 * tpow (2*p.1) p.2 := by
  have h := coeff_unique (a := fun n => (z n : ℂ))
    (b := fun N => ((∑ p ∈ antidiagonal N, c p.1 * tpow (2*p.1) p.2 : ℝ) : ℂ))
    (f := fun w => ∑' n, (z n : ℂ) * w^n) (r := 1/100) (by norm_num)
    (fun w hw => (z_summable hz hs (by linarith)).of_norm.hasSum) (by
      intro w hw
      have hw12 : ‖w‖ < 1/12 := by linarith
      have hsm : Summable (fun p => ‖dfam c w p‖) := by
        rw [summable_prod_of_nonneg (fun _ => norm_nonneg _)]
        have hw' : ‖((‖w‖ : ℝ) : ℂ)‖ = ‖w‖ := by simp
        have hrow (m : ℕ) : HasSum (fun i => ‖dfam c w (m, i)‖)
            (c m * (‖w‖ * (treeSeries (‖w‖ : ℂ)).re^2)^m) := by
          have h1 := (tpow_sum (w := (‖w‖ : ℂ)) (by rwa [hw']) (2*m))
          have h2 : HasSum (fun i => (tpow (2*m) i * ‖w‖^i : ℝ))
              ((treeSeries (‖w‖ : ℂ)).re^(2*m)) := by
            have h3 := h1.1.of_norm.hasSum
            rw [h1.2, ← (tree_real (norm_nonneg w) hw12).1] at h3
            rw [← Complex.hasSum_ofReal]
            simpa only [Complex.ofReal_mul, Complex.ofReal_pow] using h3
          have h4 := h2.mul_left (c m * ‖w‖^m)
          rw [mul_pow, ← pow_mul, ← mul_assoc]
          refine h4.congr_fun fun i => ?_
          rw [dfam_norm hc]; ring
        refine ⟨fun m => (hrow m).summable, ?_⟩
        simp only [(hrow _).tsum_eq]
        have h5 := (core_near_zero hz0 hz hs hcz
          (small_argument (w := (‖w‖ : ℂ)) (by rwa [hw']))).1
        refine h5.congr fun m => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hc m), norm_mul, hw',
          norm_pow, ← (tree_real (norm_nonneg w) hw12).1, Complex.norm_real, Complex.ofReal_re,
          Real.norm_eq_abs, sq_abs]
      have h1 := hasSum_antidiagonal hsm.of_norm
      simp only [dfam_diag, dfam_row c hw12] at h1
      convert h1 using 1
      have hv := small_argument hw
      rw [(core_near_zero hz0 hz hs hcz hv).2]
      have hT := treeSeries_equation hw12
      have hT' : 1 + 3*(w * treeSeries w^2) = treeSeries w := by rw [← mul_assoc]; exact hT.symm
      have hT0 : treeSeries w ≠ 0 := by
        intro h0
        have : 3*(w * treeSeries w^2) = -1 := by linear_combination hT' + h0
        have h6 := congrArg norm this
        rw [norm_mul, norm_neg, norm_one] at h6; norm_num at h6
        rw [norm_mul] at hv; norm_num at hv; linarith
      refine tsum_congr fun n => ?_
      rw [hT', mul_div_cancel_right₀ _ (pow_ne_zero 2 hT0)])
  exact_mod_cast congrFun h N

include hc in
theorem dfam_summable {w : ℂ} (hw : ‖w‖ ≤ 1/32) : Summable (fun p => ‖dfam c w p‖) := by
  have h : Summable (fun p : ℕ × ℕ => c p.1 * tpow (2*p.1) p.2 * (1/32 : ℝ)^(p.1+p.2)) := by
    refine summable_of_antidiagonal (fun p => mul_nonneg (mul_nonneg (hc _) (tpow_nonneg _ _))
      (by positivity)) (hs.congr fun N => ?_)
    rw [coefficients hz0 hz hc hs hcz N, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [Finset.mem_antidiagonal.1 hp]
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
  rw [dfam_norm hc]
  gcongr
  exact mul_nonneg (hc _) (tpow_nonneg _ _)

include hc in
/-- The factorization in the whole closed disk of radius `1/32`. -/
theorem factorization {w : ℂ} (hw : ‖w‖ ≤ 1/32) :
    ∑' n, (z n : ℂ) * w^n = ∑' m, (c m : ℂ) * (w * treeSeries w^2)^m := by
  have h1 := (hasSum_antidiagonal (dfam_summable hz0 hz hc hs hcz hw).of_norm).tsum_eq
  simp only [dfam_diag, dfam_row c (hw.trans_lt (by norm_num)),
    ← coefficients hz0 hz hc hs hcz] at h1
  exact h1

include hc in
theorem core_critical : Summable (fun m => c m *
    ((1/32 : ℝ) * (treeSeries ((1/32 : ℝ) : ℂ)).re^2)^m) := by
  have hw : ‖(((1/32 : ℝ)) : ℂ)‖ ≤ 1/32 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have h1 := (dfam_summable hz0 hz hc hs hcz hw).of_norm.prod
  simp only [dfam_row c (hw.trans_lt (by norm_num))] at h1
  rw [← Complex.summable_ofReal]
  refine h1.congr fun m => ?_
  rw [← (tree_real (by norm_num) (by norm_num)).1]; push_cast; rfl
end
end CriticalFK.P72
