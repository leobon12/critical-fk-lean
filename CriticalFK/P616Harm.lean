import CriticalFK.P603Disk
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! P616, the lateral field of the disk against the one of the sphere (1): the random harmonic function
`E(u) = ∑ (a_n Re u^n + b_n Im u^n) / √n` on the unit disk, with independent standard Gaussian coefficients. Its covariance is
`-log|1 - x ȳ|` (`P603.mixK`), that is, `latD - latC`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P616
open MoT MoT.S03F1 CriticalFK.S49

abbrev Mode := ℕ × Bool
/-- `Re u^n / √n`, `Im u^n / √n`. -/
def mode (i : Mode) (u : ℂ) : ℝ := (if i.2 then (u ^ (i.1 + 1)).re else (u ^ (i.1 + 1)).im) / Real.sqrt (i.1 + 1)
def harm (a : Mode → ℝ) (u : ℂ) : ℝ := ∑' i, a i * mode i u

theorem mode_cont (i : Mode) : Continuous (mode i) := by
  unfold mode
  split_ifs
  · exact (Complex.continuous_re.comp (continuous_pow _)).div_const _
  · exact (Complex.continuous_im.comp (continuous_pow _)).div_const _

theorem mode_le (i : Mode) (u : ℂ) : |mode i u| ≤ ‖u‖ ^ (i.1 + 1) := by
  have h1 : 1 ≤ Real.sqrt (i.1 + 1) := Real.one_le_sqrt.2 (by have := Nat.cast_nonneg (α := ℝ) i.1; linarith)
  have h2 : |(if i.2 then (u ^ (i.1 + 1)).re else (u ^ (i.1 + 1)).im)| ≤ ‖u‖ ^ (i.1 + 1) := by
    rw [← norm_pow]
    split_ifs
    · exact Complex.abs_re_le_norm _
    · exact Complex.abs_im_le_norm _
  unfold mode
  rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (i.1 + 1))]
  exact (div_le_self (abs_nonneg _) h1).trans h2

/-! ## The kernel -/

theorem mode_mul (n : ℕ) (z w : ℂ) : mode (n, true) z * mode (n, true) w + mode (n, false) z * mode (n, false) w =
    ((z * star w) ^ (n + 1) / ((n : ℂ) + 1)).re := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  have h : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt hn.le
  have e : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
  have hc : (star w) ^ (n + 1) = star (w ^ (n + 1)) := (star_pow w (n + 1)).symm
  rw [e, Complex.div_ofReal_re, mul_pow, hc]
  simp only [mode, ite_true, Bool.false_eq_true, ite_false, div_mul_div_comm, h]
  rw [← add_div]
  congr 1
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

theorem mode_summable {z w : ℂ} {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ 1) :
    Summable fun i : Mode => |mode i z * mode i w| := by
  have hg : Summable fun n : ℕ => r ^ (n + 1) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr h1)
  have : Summable fun i : Mode => r ^ (i.1 + 1) * (1 : ℝ) := by
    refine Summable.mul_of_nonneg (f := fun n : ℕ => r ^ (n + 1)) (g := fun _ : Bool => (1 : ℝ)) hg (Summable.of_finite) (fun n => ?_) fun _ => zero_le_one
    exact pow_nonneg hr _
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun i => ?_) this
  rw [abs_mul]
  exact mul_le_mul ((mode_le i z).trans (pow_le_pow_left₀ (norm_nonneg _) hz _))
    ((mode_le i w).trans (pow_le_one₀ (norm_nonneg _) hw)) (abs_nonneg _) (pow_nonneg hr _)

theorem mode_sum {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ ≤ 1) : HasSum (fun i : Mode => mode i z * mode i w) (P603.mixK z w) := by
  have hs := (mode_summable (norm_nonneg z) hz le_rfl hw).of_abs
  have hzw : ‖z * star w‖ < 1 := by
    rw [norm_mul, norm_star]; exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans_lt hz
  have h1 : HasSum (fun n : ℕ => ((z * star w) ^ (n + 1) / ((n : ℂ) + 1)).re) (P603.mixK z w) := by
    have h := Complex.hasSum_re ((hasSum_nat_add_iff' 1).2 (Complex.hasSum_taylorSeries_neg_log hzw))
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.cast_zero, div_zero, sub_zero, Complex.neg_re, Complex.log_re,
      Nat.cast_add, Nat.cast_one] at h
    exact h
  have h2 : ∀ n : ℕ, HasSum (fun b : Bool => mode (n, b) z * mode (n, b) w) (((z * star w) ^ (n + 1) / ((n : ℂ) + 1)).re) := fun n => by
    have := hasSum_fintype fun b : Bool => mode (n, b) z * mode (n, b) w
    rwa [Fintype.sum_bool, mode_mul] at this
  have h3 := hs.hasSum.prod_fiberwise h2
  rw [← h3.unique h1]; exact hs.hasSum

end CriticalFK.P616
