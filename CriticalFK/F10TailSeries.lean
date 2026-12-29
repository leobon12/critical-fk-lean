import CriticalFK.F10TailCancellation

/-! Summable first moments of the difference of the increment tails. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def tailSeriesMajorant (n : ℕ) (t : ℝ) : ℝ :=
  ((n : ℝ) + 2) * (t ^ 2 * n * (1 / (1 + t)) ^ (n - 1) +
    4 * t * (1 / (1 + t)) ^ n + (3 / 5 : ℝ) ^ n)

theorem polynomial_geometric_hasSum {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * n * r ^ (n - 1))
      ((1 + r) / (1 - r) ^ 3 + 2 / (1 - r) ^ 2) := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_pos hr] using hr1
  have h := ((hasSum_sq_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 2)).div_const r
  convert! h using 1
  · funext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
      field_simp
  · field_simp

theorem shifted_geometric_hasSum {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 2) * r ^ n)
      (r / (1 - r) ^ 2 + 2 / (1 - r)) := by
  have hn : ‖r‖ < 1 := by simpa only [Real.norm_eq_abs, abs_of_nonneg hr] using hr1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_geometric_of_norm_lt_one hn).mul_left 2)
  convert! h using 1
  funext n
  ring

theorem tailSeriesMajorant_hasSum {t : ℝ} (ht : 0 < t) :
    HasSum (fun n => tailSeriesMajorant n t) (6 / t + 111 / 4 + 16 * t + 3 * t ^ 2) := by
  let r := 1 / (1 + t)
  have hr : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h := (((polynomial_geometric_hasSum hr hr1).mul_left (t ^ 2)).add
    ((shifted_geometric_hasSum hr.le hr1).mul_left (4 * t))).add
    (shifted_geometric_hasSum (by norm_num : (0 : ℝ) ≤ 3 / 5) (by norm_num))
  convert! h using 1
  · funext n
    dsimp only [tailSeriesMajorant, r]
    ring
  · norm_num
    have he : 1 - r = t / (1 + t) := by dsimp [r]; field_simp; ring
    rw [he]
    dsimp [r]
    field_simp
    ring

theorem tailSeriesMajorant_integrable :
    IntervalIntegrable (fun u => diskDensity u *
      (6 / ((Real.pi / 2) * u) + 111 / 4 + 16 * ((Real.pi / 2) * u) +
        3 * ((Real.pi / 2) * u) ^ 2)) volume 0 1 := by
  have hc : Continuous (fun u => diskDensity u *
      (111 / 4 + 16 * ((Real.pi / 2) * u) + 3 * ((Real.pi / 2) * u) ^ 2)) :=
    diskDensity_continuous.mul (by fun_prop)
  apply ((diskLogKernel_intervalIntegrable.const_mul (24 / Real.pi)).add
    (hc.intervalIntegrable 0 1)).congr
  intro u hu
  have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
  dsimp only [Pi.add_apply]
  unfold diskDensity
  field_simp [hu'.1.ne']
  ring

theorem tailDifference_weighted_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 2) * diskAverage (tailDifferenceKernel n)) := by
  let F : ℕ → ℝ → ℝ := fun n u => ((n : ℝ) + 2) * tailDifferenceKernel n u
  let B : ℕ → ℝ → ℝ := fun n u => tailSeriesMajorant n ((Real.pi / 2) * u)
  have hb (n : ℕ) (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) : |F n u| ≤ B n u := by
    have ht : 0 < (Real.pi / 2) * u := by positivity [Real.pi_pos, hu.1]
    have htb : (Real.pi / 2) * u - 1 ≤ 3 / 5 := by
      have := mul_le_of_le_one_right (by positivity : 0 ≤ Real.pi / 2) hu.2
      linarith [Real.pi_lt_d2]
    have h := mul_le_mul_of_nonneg_left
      (rational_power_difference ht (by norm_num : (0 : ℝ) ≤ 3 / 5) htb n)
      (show 0 ≤ (n : ℝ) + 2 by positivity)
    simpa only [F, B, tailDifferenceKernel, tailSeriesMajorant, criticalBase,
      abs_mul, abs_of_nonneg (show 0 ≤ (n : ℝ) + 2 by positivity)] using h
  have hB (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) 1) :=
    tailSeriesMajorant_hasSum (show 0 < (Real.pi / 2) * u by positivity [Real.pi_pos, hu.1])
  have h := diskAverage_hasSum_of_dominated
    (F := F) (B := B) (f := fun u => ∑' n, F n u)
    (b := fun u => 6 / ((Real.pi / 2) * u) + 111 / 4 + 16 * ((Real.pi / 2) * u) +
      3 * ((Real.pi / 2) * u) ^ 2)
    (fun n => by dsimp [F, tailDifferenceKernel]; fun_prop)
    hb hB tailSeriesMajorant_integrable
    (fun u hu => (Summable.of_norm_bounded (hB u hu).summable
      (fun n => by simpa only [Real.norm_eq_abs] using hb n u hu)).hasSum)
  simpa only [F, diskAverage_smul] using h.summable

end CriticalFK.F10
