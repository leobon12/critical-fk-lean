import CriticalFK.F10FaceCoefficients

/-! The negative-binomial transform of the spectral moments. -/
noncomputable section
open Set MeasureTheory
open scoped NNReal BigOperators
namespace CriticalFK.F10

theorem nbKernel_power_hasSum (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun l => (nbKernel k l : ℝ) * x ^ l) (1 / (2 - x) ^ (k + 1)) := by
  have hr : ‖x / 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_div]
    norm_num
    linarith
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one k hr).mul_right
    ((1 / 2 : ℝ) ^ (k + 1))
  have hfun : (fun l => ((l + k).choose k : ℝ) * (x / 2) ^ l * (1 / 2) ^ (k + 1)) =
      fun l => (nbKernel k l : ℝ) * x ^ l := by
    funext l
    rw [Nat.add_comm l k, Nat.choose_symm_add]
    simp only [nbKernel, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, pow_add, div_pow, one_pow]
    ring
  rw [hfun] at h
  have he : (1 / (1 - x / 2) ^ (k + 1)) * (1 / 2) ^ (k + 1) =
      1 / (2 - x) ^ (k + 1) := by
    rw [show (1 : ℝ) - x / 2 = (2 - x) / 2 by ring, div_pow, div_pow, one_pow]
    field_simp
  rw [he] at h
  exact h

theorem nbMoment_dominator_bound (k : ℕ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |1 / (2 - |criticalBase u|) ^ (k + 1)| ≤ 1 := by
  have hb : 1 ≤ 2 - |criticalBase u| := by linarith [criticalBase_abs_lt_one hu]
  have hp : 1 ≤ (2 - |criticalBase u|) ^ (k + 1) := one_le_pow₀ hb
  rw [abs_of_nonneg (by positivity)]
  exact (div_le_one (by positivity)).mpr hp

theorem criticalMoment_nb_hasSum (k : ℕ) :
    HasSum (fun l => (nbKernel k l : ℝ) * criticalMoment l)
      (diskAverage (fun u => 1 / (1 + (Real.pi / 2) * u) ^ (k + 1))) := by
  have h := diskAverage_hasSum_of_dominated
    (F := fun l u => (nbKernel k l : ℝ) * criticalBase u ^ l)
    (B := fun l u => (nbKernel k l : ℝ) * |criticalBase u| ^ l)
    (f := fun u => 1 / (2 - criticalBase u) ^ (k + 1))
    (b := fun u => 1 / (2 - |criticalBase u|) ^ (k + 1))
    (fun l => by fun_prop)
    (fun l u _ => by
      rw [abs_mul, abs_of_nonneg (NNReal.coe_nonneg _), abs_pow])
    (fun u hu => nbKernel_power_hasSum k (by simpa only [abs_abs] using (criticalBase_abs_lt_one hu).le))
    (diskAverage_integrable (M := 1) (by fun_prop) (fun u hu => nbMoment_dominator_bound k hu))
    (fun u hu => nbKernel_power_hasSum k (criticalBase_abs_lt_one hu).le)
  simp only [diskAverage_smul, diskAverage_criticalBase] at h
  have he : (fun u => 1 / (2 - criticalBase u) ^ (k + 1)) =
      fun u => 1 / (1 + (Real.pi / 2) * u) ^ (k + 1) := by
    funext u
    congr 2
    unfold criticalBase
    ring
  rw [he] at h
  exact h

end CriticalFK.F10
