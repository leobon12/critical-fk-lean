import CriticalFK.F10SpectralMass
import CriticalFK.F10AverageSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! A geometric majorant for the differences in the face term of the loop equation. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def criticalBase (u : ℝ) : ℝ := 1 - (Real.pi / 2) * u

def faceMajorant (n : ℕ) (u : ℝ) : ℝ :=
  ((Real.pi / 2) * u / 2) * ((1 + |criticalBase u|) / 2) ^ n

def faceMajorantSum (u : ℝ) : ℝ :=
  (Real.pi / 2) * u / (1 - |criticalBase u|)

def faceSeriesKernel (p n : ℕ) (u v : ℝ) : ℝ :=
  ((Real.pi / 2) * u / 2) * criticalBase u ^ p *
    ((criticalBase u + criticalBase v) / 2) ^ n

theorem criticalBase_abs_lt_one {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |criticalBase u| < 1 := by
  have h := (spectral_geometric_majorant
    (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2)
    (by linarith [Real.pi_lt_four]) hu.1.le hu.2).1
  have hpos : 0 < (2 - Real.pi / 2) * u := by
    apply mul_pos _ hu.1
    linarith [Real.pi_lt_four]
  exact h.trans_lt (by linarith)

theorem faceMajorant_hasSum {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun n => faceMajorant n u) (faceMajorantSum u) := by
  have hr : |(1 + |criticalBase u|) / 2| < 1 := by
    rw [abs_of_nonneg (by positivity)]
    linarith [criticalBase_abs_lt_one hu]
  convert! (hasSum_geometric_of_abs_lt_one hr).mul_left ((Real.pi / 2) * u / 2) using 1
  unfold faceMajorantSum
  field_simp
  ring

theorem faceMajorantSum_bound {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |faceMajorantSum u| ≤ Real.pi / (4 - Real.pi) := by
  have hb : 0 < 2 - Real.pi / 2 := by linarith [Real.pi_lt_four]
  have hden : 0 < 1 - |criticalBase u| := by linarith [criticalBase_abs_lt_one hu]
  have hu0 := hu.1
  have hmajor := (spectral_geometric_majorant
    (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2)
    (by linarith [Real.pi_lt_four]) hu.1.le hu.2).1
  change |1 - (Real.pi / 2) * u| ≤ _ at hmajor
  change |criticalBase u| ≤ _ at hmajor
  unfold faceMajorantSum
  rw [abs_of_nonneg (by positivity)]
  rw [div_le_div_iff₀ hden (by linarith [Real.pi_lt_four] : 0 < 4 - Real.pi)]
  nlinarith [mul_le_mul_of_nonneg_left hmajor Real.pi_pos.le]

theorem faceSeriesKernel_bound (p n : ℕ) {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    |faceSeriesKernel p n u v| ≤ faceMajorant n u := by
  have hu0 := hu.1
  have hc : 0 ≤ (Real.pi / 2) * u / 2 := by positivity
  have hp : |criticalBase u| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _)
    (criticalBase_abs_lt_one hu).le
  have hr : |(criticalBase u + criticalBase v) / 2| ≤ (1 + |criticalBase u|) / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le (criticalBase u) (criticalBase v)
    linarith [criticalBase_abs_lt_one hv]
  unfold faceSeriesKernel faceMajorant
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_pow, abs_pow]
  calc
    _ ≤ ((Real.pi / 2) * u / 2) * 1 * ((1 + |criticalBase u|) / 2) ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hc)
        (pow_le_pow_left₀ (abs_nonneg _) hr n) (by positivity) (by positivity)
    _ = _ := by ring

theorem faceSeriesKernel_hasSum (p : ℕ) {u v : ℝ}
    (hu : u ∈ Ioc (0 : ℝ) 1) (hv : v ∈ Ioc (0 : ℝ) 1) :
    HasSum (fun n => faceSeriesKernel p n u v) (u * criticalBase u ^ p / (u + v)) := by
  have hr : |(criticalBase u + criticalBase v) / 2| < 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h := abs_add_le (criticalBase u) (criticalBase v)
    linarith [criticalBase_abs_lt_one hu, criticalBase_abs_lt_one hv]
  convert! (hasSum_geometric_of_abs_lt_one hr).mul_left
    (((Real.pi / 2) * u / 2) * criticalBase u ^ p) using 1
  rw [show 1 - (criticalBase u + criticalBase v) / 2 =
    (Real.pi / 4) * (u + v) by unfold criticalBase; ring]
  field_simp [Real.pi_ne_zero, ne_of_gt (add_pos hu.1 hv.1)]
  ring

end CriticalFK.F10
