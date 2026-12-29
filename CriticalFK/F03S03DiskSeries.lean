import CriticalFK.F03S03Actual
import CriticalFK.P71Disks
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.F03

lemma S03_partition_two_ne_top (h : S03.E3_5) {x : ℝ} (hx : 0 < x) (hxX : x < S03.X) :
    S03.diskPartition 2 x ≠ ⊤ := by
  let C := S03.spectralCut x
  obtain ⟨hl, hr, _, _, _, hc, _, hlz, hrz, hp, _, hm, _⟩ := S03_resolvent_of_elliptic h x hx hxX
  have hlr : C.left < C.right := hl.trans_lt hr
  have hn (y : ℝ) (hy : y ∈ Icc C.left C.right) : 0 ≤ C.rho y := by
    rcases eq_or_lt_of_le hy.1 with he | he
    · rw [← he]; exact hlz.ge
    rcases eq_or_lt_of_le hy.2 with he' | he'
    · rw [he']; exact hrz.ge
    exact (hp y ⟨he, he'⟩).le
  have hF : 0 < S03.F 2 x := by
    rw [hm 2]
    apply intervalIntegral.integral_pos hlr ((continuousOn_id.pow 2).mul hc)
    · intro y hy
      exact mul_nonneg (sq_nonneg y) (hn y ⟨hy.1.le, hy.2⟩)
    · refine ⟨C.right/2, ⟨by dsimp [C]; linarith, by dsimp [C]; linarith⟩, ?_⟩
      apply mul_pos (sq_pos_of_pos (half_pos hr))
      apply hp
      constructor <;> dsimp [C] <;> linarith
  intro ht
  rw [S03.F, ht, ENNReal.toReal_top] at hF
  exact (lt_irrefl _ hF).elim

lemma S03_even_partition (x : ℝ) : S03.diskPartition 2 x =
    ∑' n : ℕ, S03.diskCoefficient 2 (2*n) * ENNReal.ofReal x ^ (2*n) := by
  rw [P71.partition_expansion]
  symm
  apply Function.Injective.tsum_eq
    (f := fun N : ℕ => S03.diskCoefficient 2 N * ENNReal.ofReal x ^ N)
    (show Function.Injective (fun n : ℕ => 2*n) from fun a b he => by
      change 2*a = 2*b at he
      omega)
  intro N hN
  by_contra hout
  have hc : S03.diskCoefficient 2 N = 0 := by
    unfold S03.diskCoefficient
    apply ENNReal.tsum_eq_zero.mpr
    intro D
    apply ite_eq_right
    intro he
    have hm := P71.volume_mod_two D
    have hN2 : N % 2 = 0 := by omega
    exact hout ⟨N/2, by change 2*(N/2) = N; omega⟩
  simp only [Function.mem_support, hc, zero_mul, ne_eq, not_true_eq_false] at hN

def S03_diskSeriesCoefficient (n : ℕ) : ℝ :=
  (S03.diskCoefficient 2 (2*n)).toReal * S03.X^(2*n)

lemma S03_diskSeriesCoefficient_nonneg (n : ℕ) : 0 ≤ S03_diskSeriesCoefficient n := by
  unfold S03_diskSeriesCoefficient
  exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg P77.X_pos.le _)

lemma S03_even_F {x : ℝ} (hx : 0 ≤ x) : S03.F 2 x =
    ∑' n : ℕ, (S03.diskCoefficient 2 (2*n)).toReal * x^(2*n) := by
  unfold S03.F
  rw [S03_even_partition, ENNReal.tsum_toReal_eq]
  · simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx]
  · intro n
    obtain ⟨k, hk⟩ := P71.coefficient_nat 2 (2*n)
    rw [hk]
    finiteness

lemma S03_disk_series_summable (h : S03.E3_5) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    Summable (fun n : ℕ => S03_diskSeriesCoefficient n*r^n) := by
  have hs : 0 < sqrt r := sqrt_pos.mpr hr
  have hs1 : sqrt r < 1 := by nlinarith [sq_sqrt hr.le]
  have hx : S03.X*sqrt r ∈ Ioo 0 S03.X :=
    ⟨mul_pos P77.X_pos hs, by nlinarith [P77.X_pos]⟩
  have ht := S03_partition_two_ne_top h hx.1 hx.2
  rw [S03_even_partition] at ht
  have hi := ENNReal.summable_toReal ht
  convert! hi using 1
  funext n
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.1.le,
    S03_diskSeriesCoefficient, mul_pow, pow_mul, sq_sqrt hr.le]
  ring

lemma S03_G_real {r : ℝ} (hr : 0 ≤ r) :
    S03.G (r : ℂ) = (S03.F 2 (S03.X*sqrt r) : ℂ) := by
  rw [S03_even_F (mul_nonneg P77.X_pos.le (sqrt_nonneg r)), Complex.ofReal_tsum]
  unfold S03.G
  apply tsum_congr
  intro n
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, pow_mul, sq_sqrt hr]
  ring

lemma S03_G_differentiable (h : S03.E3_5) : DifferentiableOn ℂ S03.G (Metric.ball 0 1) := by
  intro z hz
  have hz1 : ‖z‖ < 1 := by simpa using hz
  let r := (‖z‖+1)/2
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ < r := by dsimp [r]; linarith
  have hd : DifferentiableOn ℂ S03.G (Metric.ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm (S03_disk_series_summable h hr hr1)
      (fun n => by fun_prop) Metric.isOpen_ball
    intro n w hw
    have hwr : ‖w‖ < r := by simpa using hw
    change ‖(S03_diskSeriesCoefficient n : ℂ)*w^n‖ ≤ _
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (S03_diskSeriesCoefficient_nonneg n)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr.le n)
      (S03_diskSeriesCoefficient_nonneg n)
  exact (hd.differentiableAt (Metric.isOpen_ball.mem_nhds (by simpa using hzr))).differentiableWithinAt

end CriticalFK.F03
