import CriticalFK.F02Coefficients
import CriticalFK.P71Disks
import CriticalFK.S03StatementsAnalytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Convergence and Taylor coefficients of the actual degree-two disk
series. Finiteness is used only at the critical point, before transfer. -/
noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace CriticalFK.F02

def diskSeriesCoefficient (n : ℕ) : ℝ :=
  (S03.diskCoefficient 2 (2*n)).toReal * S03.X^(2*n)

theorem diskSeriesCoefficient_nonneg (n : ℕ) : 0 ≤ diskSeriesCoefficient n := by
  unfold diskSeriesCoefficient
  exact mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (by unfold S03.X; positivity) _)

theorem summable_diskSeriesCoefficient (hfin : S03.diskPartition 2 S03.X ≠ ⊤) :
    Summable diskSeriesCoefficient := by
  have hs := ENNReal.summable_toReal (by
    rw [← P71.partition_expansion]
    exact hfin)
  have hi : Function.Injective (fun n : ℕ => 2*n) := by intro a b h; dsimp only at h; omega
  have hh := hs.comp_injective hi
  change Summable (fun n => (S03.diskCoefficient 2 (2*n)).toReal * S03.X^(2*n))
  simpa only [Function.comp_def, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (show 0 ≤ S03.X by unfold S03.X; positivity),
    diskSeriesCoefficient] using hh

theorem diskSeries_term_bound (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(diskSeriesCoefficient n : ℂ)*z^n‖ ≤ diskSeriesCoefficient n := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (diskSeriesCoefficient_nonneg n)]
  exact mul_le_of_le_one_right (diskSeriesCoefficient_nonneg n)
    (pow_le_one₀ (norm_nonneg _) hz)

theorem differentiableOn_diskSeries (hfin : S03.diskPartition 2 S03.X ≠ ⊤) :
    DifferentiableOn ℂ S03.G (ball 0 1) := by
  apply Complex.differentiableOn_tsum_of_summable_norm
    (summable_diskSeriesCoefficient hfin)
    (fun n => ((differentiable_const _).mul (differentiable_id.pow n)).differentiableOn)
    isOpen_ball
  intro n z hz
  exact diskSeries_term_bound n (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz))

theorem hasFPowerSeriesAt_diskSeries (hfin : S03.diskPartition 2 S03.X ≠ ⊤) :
    HasFPowerSeriesAt S03.G
      (FormalMultilinearSeries.ofScalars ℂ (fun n => (diskSeriesCoefficient n : ℂ))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1)] with z hz
  have hs : Summable (fun n => (diskSeriesCoefficient n : ℂ)*z^n) :=
    Summable.of_norm_bounded (summable_diskSeriesCoefficient hfin)
      (fun n => diskSeries_term_bound n (le_of_lt (by simpa only [mem_ball, dist_zero_right] using hz)))
  simpa only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, mul_comm,
    zero_add, S03.G, diskSeriesCoefficient] using hs.hasSum

theorem coefficient_diskSeries (hfin : S03.diskPartition 2 S03.X ≠ ⊤) (n : ℕ) :
    coefficient S03.G n = (diskSeriesCoefficient n : ℂ) := by
  have hs := hasFPowerSeriesAt_diskSeries hfin
  have he := hs.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hs
  simpa only [FormalMultilinearSeries.coeff_ofScalars, coefficient] using
    congrArg (fun p => p.coeff n) he

theorem diskSeriesCoefficient_eq (h32 : S03.E3_2) {n : ℕ} (hn : 0 < n) :
    diskSeriesCoefficient n = S03.normalizedZ n / 2 := by
  have hz : 0 ≤ S03.Z n := by
    simp only [S03.Z, dif_pos hn]
    positivity
  rw [diskSeriesCoefficient, h32.2.2.1 n hn,
    ENNReal.toReal_ofReal (div_nonneg hz (by norm_num)), S03.normalizedZ]
  ring

end CriticalFK.F02
