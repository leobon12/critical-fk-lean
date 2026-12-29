import CriticalFK.F10BinomialKernel
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
open Real Filter
open scoped Topology BigOperators

namespace CriticalFK.P76
open F10

lemma nbKernel_symm (k l : ℕ) : nbKernel k l = nbKernel l k := by
  unfold nbKernel
  rw [Nat.add_comm l k, Nat.choose_symm_add]

lemma hasSum_nbKernel_row (k : ℕ) : HasSum (fun l => (nbKernel k l : ℝ)) 1 := by
  simpa only [nbKernel_symm k, NNReal.coe_one] using
    (NNReal.hasSum_coe.mpr (hasSum_nbKernel k))

lemma summable_kernel_majorant {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*r^z.1) := by
  apply (summable_prod_of_nonneg (fun z => mul_nonneg (NNReal.coe_nonneg _) (pow_nonneg hr0 _))).mpr
  constructor
  · intro k
    exact (hasSum_nbKernel_row k).summable.mul_right (r^k)
  · have he (k : ℕ) : (∑' l, (nbKernel k l : ℝ)*r^k) = r^k := by
      simpa using ((hasSum_nbKernel_row k).mul_right (r^k)).tsum_eq
    simp_rw [he]
    exact summable_geometric_of_lt_one hr0 hr1

lemma kernel_term_norm_le {u v r : ℝ} (hu : |u| ≤ r) (hv : |v| ≤ 1)
    (k l : ℕ) : ‖(nbKernel k l : ℝ)*u^k*v^l‖ ≤ (nbKernel k l : ℝ)*r^k := by
  have hr : 0 ≤ r := (abs_nonneg u).trans hu
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  calc
    _ ≤ (nbKernel k l : ℝ)*r^k*1 := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hu _) (NNReal.coe_nonneg _))
      (by simpa using pow_le_pow_left₀ (abs_nonneg v) hv l)
      (pow_nonneg (abs_nonneg _) _) (by positivity)
    _ = _ := mul_one _

lemma kernel_series_summable {u v : ℝ} (hu : |u| < 1) (hv : |v| ≤ 1) :
    Summable (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*u^z.1*v^z.2) :=
  (summable_kernel_majorant (abs_nonneg u) hu).of_norm_bounded
    (fun z => kernel_term_norm_le le_rfl hv z.1 z.2)

lemma hasSum_kernel_row {v : ℝ} (hv : |v| < 1) (k : ℕ) :
    HasSum (fun l => (nbKernel k l : ℝ)*v^l) (1/(2-v)^(k+1)) := by
  have hv2 : ‖v/2‖ < 1 := by rw [norm_div, Real.norm_eq_abs]; norm_num; linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hv2).mul_left ((1/2:ℝ)^(k+1))
  have ht : (1/2:ℝ)^(k+1)*(1/(1-v/2)^(k+1)) = 1/(2-v)^(k+1) := by
    rw [← one_div_pow, ← mul_pow, ← one_div_pow]
    congr 1
    field_simp
    <;> ring
  rw [ht] at h
  convert! h using 1
  funext l
  simp only [nbKernel, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  rw [Nat.add_comm l k, Nat.choose_symm_add]
  rw [show k+l+1 = (k+1)+l by omega, pow_add, div_pow]
  ring

/-- The negative-binomial double series is the reflected resolvent kernel. -/
theorem hasSum_kernel_series {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1) :
    HasSum (fun z : ℕ × ℕ => (nbKernel z.1 z.2 : ℝ)*u^z.1*v^z.2) (1/(2-u-v)) := by
  have hs := kernel_series_summable hu hv.le
  have hv' : v < 1 := (le_abs_self v).trans_lt hv
  have hd : 0 < 2-v := by linarith
  have hr : ‖u/(2-v)‖ < 1 := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hd]
    exact (div_lt_one hd).mpr (by linarith)
  have hk (k : ℕ) : (∑' l, (nbKernel k l : ℝ)*u^k*v^l) =
      (1/(2-v))*(u/(2-v))^k := by
    have h := ((hasSum_kernel_row hv k).mul_left (u^k)).tsum_eq
    simp only [mul_left_comm (u^k) (nbKernel k _ : ℝ), ← mul_assoc] at h
    convert h using 1
    rw [div_pow, pow_succ]
    field_simp
  have he : (∑' z : ℕ × ℕ, (nbKernel z.1 z.2 : ℝ)*u^z.1*v^z.2) = 1/(2-u-v) := by
    rw [hs.tsum_prod]
    simp_rw [hk]
    rw [((hasSum_geometric_of_norm_lt_one hr).mul_left (1/(2-v))).tsum_eq]
    field_simp
    <;> ring
  exact he ▸ hs.hasSum

end CriticalFK.P76
