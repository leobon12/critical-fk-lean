import CriticalFK.S03DefsAnalytic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Algebra.Order.Antidiag.Prod

/-! The series of weighted plane trees and its powers. -/
noncomputable section
open Filter Set Finset
open scoped Topology
namespace CriticalFK.P72
open S03

def tcoef (n : ℕ) : ℝ := (catalan n : ℝ) * 3 ^ n
theorem tcoef_nonneg (n : ℕ) : 0 ≤ tcoef n := by unfold tcoef; positivity
theorem tcoef_zero : tcoef 0 = 1 := by simp [tcoef]
theorem tcoef_one : tcoef 1 = 3 := by simp [tcoef]

theorem tcoef_def (n : ℕ) : tcoef n = (catalan n : ℝ) * 3 ^ n := rfl

theorem tcoef_le (n : ℕ) : tcoef n ≤ 12 ^ n := by
  have h1 : catalan n ≤ 4 ^ n := by
    calc catalan n ≤ (n+1) * catalan n := Nat.le_mul_of_pos_left _ (by omega)
      _ = (2*n).choose n := succ_mul_catalan_eq_centralBinom n
      _ ≤ 2 ^ (2*n) := Nat.choose_le_two_pow _ _
      _ = 4 ^ n := by rw [pow_mul]; norm_num
  unfold tcoef
  calc (catalan n : ℝ) * 3 ^ n ≤ 4 ^ n * 3 ^ n := by gcongr; exact_mod_cast h1
    _ = 12 ^ n := by rw [← mul_pow]; norm_num

theorem treeTerm (w : ℂ) (n : ℕ) :
    ((Nat.choose (2*n) n : ℂ) / (n+1)) * (3*w)^n = (tcoef n : ℂ) * w^n := by
  have h : ((n : ℂ) + 1) * (catalan n : ℂ) = (Nat.choose (2*n) n : ℂ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have h1 : (n : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero n
  rw [← h, mul_div_cancel_left₀ _ h1, mul_pow]; unfold tcoef; push_cast; ring

theorem tree_summable {w : ℂ} (hw : ‖w‖ < 1/12) :
    Summable (fun n => ‖(tcoef n : ℂ) * w^n‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (r := 12 * ‖w‖) (by positivity) (by linarith))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (tcoef_nonneg n), mul_pow]
  gcongr; exact tcoef_le n

theorem treeSeries_eq (w : ℂ) : treeSeries w = ∑' n, (tcoef n : ℂ) * w^n :=
  tsum_congr (treeTerm w)

theorem treeSeries_differentiable :
    DifferentiableOn ℂ treeSeries (Metric.ball 0 (1/12)) := by
  intro w hw
  have hw' : ‖w‖ < 1/12 := by simpa using hw
  obtain ⟨r, hr1, hr2⟩ := exists_between hw'
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hr1.le
  have h : DifferentiableOn ℂ (fun w => ∑' n, (tcoef n : ℂ) * w^n) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (u := fun n => (12 * r)^n)
      (summable_geometric_of_lt_one (by positivity) (by linarith)) (fun n => by fun_prop)
      Metric.isOpen_ball (fun n v hv => ?_)
    have hv' : ‖v‖ < r := by simpa using hv
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (tcoef_nonneg n), mul_pow]
    gcongr; exact tcoef_le n
  have h2 := (h w (by simpa using hr1)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using hr1))
  rw [show treeSeries = _ from funext treeSeries_eq]
  exact h2.differentiableWithinAt

theorem tcoef_succ (n : ℕ) :
    tcoef (n+1) = 3 * ∑ p ∈ antidiagonal n, tcoef p.1 * tcoef p.2 := by
  unfold tcoef
  rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.mem_antidiagonal.1 hp, Nat.cast_mul]; ring

theorem treeSeries_equation {w : ℂ} (hw : ‖w‖ < 1/12) :
    treeSeries w = 1 + 3*w*treeSeries w^2 := by
  have hs := tree_summable hw
  have h := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs
  rw [treeSeries_eq, pow_two, h, hs.of_norm.tsum_eq_zero_add, tcoef_zero, ← tsum_mul_left]
  congr 1
  · simp
  · refine tsum_congr fun n => ?_
    rw [tcoef_succ]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.mem_antidiagonal.1 hp]; ring

/-- Coefficients of the powers of the tree series. -/
def tpow : ℕ → ℕ → ℝ
  | 0, i => if i = 0 then 1 else 0
  | k+1, i => ∑ p ∈ antidiagonal i, tcoef p.1 * tpow k p.2

theorem tpow_nonneg (k i : ℕ) : 0 ≤ tpow k i := by
  induction k generalizing i with
  | zero => unfold tpow; split <;> norm_num
  | succ k ih =>
    unfold tpow; exact Finset.sum_nonneg fun p _ => mul_nonneg (tcoef_nonneg _) (ih _)

theorem tpow_sum {w : ℂ} (hw : ‖w‖ < 1/12) (k : ℕ) :
    Summable (fun i => ‖(tpow k i : ℂ) * w^i‖) ∧
      ∑' i, (tpow k i : ℂ) * w^i = treeSeries w ^ k := by
  induction k with
  | zero =>
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) fun i hi => ?_
      have : i ≠ 0 := by simpa using hi
      simp [tpow, this]
    · rw [tsum_eq_single 0 (fun i hi => by simp [tpow, hi])]; simp [tpow]
  | succ k ih =>
    have hs := tree_summable hw
    have he (i : ℕ) : ∑ p ∈ antidiagonal i,
        ((tcoef p.1 : ℂ) * w^p.1) * ((tpow k p.2 : ℂ) * w^p.2) = (tpow (k+1) i : ℂ) * w^i := by
      rw [tpow]; push_cast; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.mem_antidiagonal.1 hp]; ring
    have h1 := summable_norm_sum_mul_antidiagonal_of_summable_norm hs ih.1
    have h2 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs ih.1
    simp only [he] at h1 h2
    exact ⟨h1, by rw [← h2, ← treeSeries_eq, ih.2, pow_succ']⟩

/-- Rearrangement of a summable double family along antidiagonals. -/
theorem hasSum_antidiagonal {f : ℕ × ℕ → ℂ} (hf : Summable f) :
    HasSum (fun m => ∑ p ∈ antidiagonal m, f p) (∑' n, ∑' j, f (n, j)) := by
  have h1 : HasSum f (∑' n, ∑' j, f (n, j)) := by
    rw [← hf.tsum_prod]; exact hf.hasSum
  have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h1
  refine h2.sigma fun m => ?_
  have h3 := hasSum_fintype (fun p : antidiagonal m => f p.1)
  rw [Finset.sum_coe_sort (antidiagonal m) f] at h3
  exact h3

theorem summable_norm_antidiagonal {f : ℕ × ℕ → ℂ} (hf : Summable (fun p => ‖f p‖)) :
    Summable (fun m => ‖∑ p ∈ antidiagonal m, f p‖) := by
  have h2 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hf
  have h3 := h2.sigma
  refine h3.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
  rw [tsum_fintype]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  exact (Finset.sum_coe_sort (antidiagonal m) (fun p => ‖f p‖)).symm

theorem summable_of_antidiagonal {f : ℕ × ℕ → ℝ} (h0 : ∀ p, 0 ≤ f p)
    (h : Summable (fun m => ∑ p ∈ antidiagonal m, f p)) : Summable f := by
  rw [← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff]
  refine (summable_sigma_of_nonneg (fun _ => h0 _)).2 ?_
  refine ⟨fun m => Summable.of_finite, ?_⟩
  refine h.congr fun m => ?_
  rw [tsum_fintype]
  exact (Finset.sum_coe_sort (antidiagonal m) f).symm

theorem coeff_unique {a b : ℕ → ℂ} {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : ∀ w, ‖w‖ < r → HasSum (fun n => a n * w^n) (f w))
    (hb : ∀ w, ‖w‖ < r → HasSum (fun n => b n * w^n) (f w)) : a = b := by
  have key : ∀ a : ℕ → ℂ, (∀ w, ‖w‖ < r → HasSum (fun n => a n * w^n) (f w)) →
      HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) 0 := by
    intro a ha
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with w hw
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using ha w (by simpa using hw)
  have h := (key a ha).eq_formalMultilinearSeries (key b hb)
  funext n
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) h
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

/-! The strict maximum of the modulus at the positive point. -/
theorem tree_real {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1/12) :
    ((treeSeries (x : ℂ)).re : ℂ) = treeSeries (x : ℂ) ∧
      HasSum (fun n => tcoef n * x^n) (treeSeries (x : ℂ)).re := by
  have hs := (tree_summable (w := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hx])).of_norm
  have h1 := hs.hasSum
  rw [← treeSeries_eq] at h1
  have h2 : HasSum (fun n => tcoef n * x^n) (treeSeries (x : ℂ)).re := by
    have := Complex.hasSum_re h1
    refine this.congr_fun fun n => ?_
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  refine ⟨?_, h2⟩
  have h3 : HasSum (fun n => (tcoef n : ℂ) * (x : ℂ)^n) ((treeSeries (x : ℂ)).re : ℂ) := by
    have := Complex.hasSum_ofReal.2 h2
    refine this.congr_fun fun n => ?_
    push_cast; rfl
  exact h3.unique h1

theorem norm_le_real {w : ℂ} (hw : ‖w‖ < 1/12) :
    ‖treeSeries w‖ ≤ (treeSeries (‖w‖ : ℂ)).re := by
  rw [treeSeries_eq w, ← (tree_real (norm_nonneg w) hw).2.tsum_eq]
  refine (norm_tsum_le_tsum_norm (tree_summable hw)).trans (le_of_eq (tsum_congr fun n => ?_))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (tcoef_nonneg n)]

theorem norm_lt_real {w : ℂ} (hw : ‖w‖ < 1/12) (hne : w ≠ (‖w‖ : ℂ)) :
    ‖treeSeries w‖ < (treeSeries (‖w‖ : ℂ)).re := by
  have hs := tree_summable hw
  have hr := (tree_real (norm_nonneg w) hw).2
  have hn (n : ℕ) : ‖(tcoef n : ℂ) * w^n‖ = tcoef n * ‖w‖^n := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (tcoef_nonneg n)]
  rw [treeSeries_eq w, ← hr.tsum_eq, ← hs.of_norm.sum_add_tsum_nat_add 2,
    ← hr.summable.sum_add_tsum_nat_add 2]
  have h2 : ‖∑' i, (tcoef (i+2) : ℂ) * w^(i+2)‖ ≤ ∑' i, tcoef (i+2) * ‖w‖^(i+2) := by
    refine (norm_tsum_le_tsum_norm ((summable_nat_add_iff (f := fun n => ‖(tcoef n : ℂ) * w^n‖) 2).2 hs)).trans
      (le_of_eq (tsum_congr fun n => hn _))
  refine (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le ?_ h2)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, tcoef_zero, tcoef_one, pow_zero, pow_one,
    zero_add, mul_one, Complex.ofReal_one]
  have hre : w.re < ‖w‖ := by
    refine lt_of_le_of_ne (Complex.re_le_norm w) fun h => hne ?_
    have h0 : 0 ≤ w.re := h ▸ norm_nonneg w
    have him : w.im = 0 := by
      have h1 := Complex.sq_norm w
      rw [← h, Complex.normSq_apply] at h1; nlinarith
    apply Complex.ext
    · rw [Complex.ofReal_re, h]
    · rw [him, Complex.ofReal_im]
  have hsq : ‖1 + ((3 : ℝ) : ℂ) * w‖^2 = 1 + 6 * w.re + 9 * ‖w‖^2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [hsq]; nlinarith
end CriticalFK.P72
