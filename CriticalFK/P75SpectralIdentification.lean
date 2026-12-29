import CriticalFK.P75SpectralRecursion
import CriticalFK.P75SpectralBounds
import CriticalFK.P75DiskIdentification

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology BigOperators NNReal ENNReal
namespace CriticalFK.P75
open F10

lemma criticalMoment_ring_nonneg (p : ℕ) (n : ℕ × ℕ) :
    0 ≤ (nbKernel n.1 n.2 : ℝ)*criticalMoment (p+n.1)*criticalMoment n.2 :=
  mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) (criticalMoment_pos _).le) (criticalMoment_pos _).le

lemma ofReal_criticalMoment_ring (p k l : ℕ) :
    ENNReal.ofReal ((nbKernel k l : ℝ)*criticalMoment (p+k)*criticalMoment l) =
      (Nat.choose (k+l) l : ℝ≥0∞)*(1/2)^(k+l+1)*
        ENNReal.ofReal (criticalMoment l)*ENNReal.ofReal (criticalMoment (p+k)) := by
  rw [ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg _) (criticalMoment_pos _).le),
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
  have hh : ((1/2 : ℝ≥0) : ℝ≥0∞) = (1/2 : ℝ≥0∞) := by norm_num
  simp only [nbKernel,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_pow,
    hh]
  ac_rfl

theorem criticalMoment_fixed :
    diskStep (fun p => ENNReal.ofReal (criticalMoment p)) =
      (fun p => ENNReal.ofReal (criticalMoment p)) := by
  funext n
  cases n with
  | zero => simp [diskStep,criticalMoment_zero]
  | succ p =>
    have h := congrArg ENNReal.ofReal (criticalMoment_succ_recursion p)
    have hb : 0 ≤ ∑ i ∈ Finset.range p, criticalMoment i*criticalMoment (p-1-i) :=
      Finset.sum_nonneg (fun i _ => mul_nonneg (criticalMoment_pos _).le (criticalMoment_pos _).le)
    have hr : 0 ≤ ∑' n : ℕ × ℕ, (nbKernel n.1 n.2 : ℝ)*criticalMoment (p+n.1)*criticalMoment n.2 :=
      tsum_nonneg (criticalMoment_ring_nonneg p)
    rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hb) (mul_nonneg (by norm_num) hr),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/8),
      ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (criticalMoment_pos _).le (criticalMoment_pos _).le),
      ENNReal.ofReal_tsum_of_nonneg (criticalMoment_ring_nonneg p)
        (critical_reflected_series p).summable] at h
    simp_rw [ENNReal.ofReal_mul (criticalMoment_pos _).le,ofReal_criticalMoment_ring] at h
    rw [ENNReal.tsum_prod'] at h
    norm_num only [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 8),
      ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 4),ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat] at h
    have hn (k : ℕ) : p+1+k-1 = p+k := by omega
    have hi : p+1-2 = p-1 := by omega
    simpa only [diskStep,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one,hn,hi] using h.symm

/-- The explicit spectral integral is the unique mass-two nonnegative law. -/
theorem criticalMoment_eq_diskCoeff (p : ℕ) :
    ENNReal.ofReal (criticalMoment p) = diskCoeff p := by
  exact congrFun (diskCoeff_unique_normalized (le_of_eq criticalMoment_fixed)
    criticalMoment_ennreal_sum) p

theorem criticalMoment_eq_diskCoeff_toReal (p : ℕ) :
    criticalMoment p = (diskCoeff p).toReal := by
  rw [← criticalMoment_eq_diskCoeff,ENNReal.toReal_ofReal (criticalMoment_pos _).le]

/-- Assembly of the critical disk estimates from the occurrence recursion. -/
theorem criticalDisk_of_occurrence_recursion (hr : CriticalFK.S03.E3_3) :
    CriticalFK.S03.U3_criticalDisk := by
  have he (p : ℕ) : CriticalFK.S03.f p = criticalMoment p :=
    (f_eq_diskCoeff_toReal hr p).trans (criticalMoment_eq_diskCoeff_toReal p).symm
  refine ⟨critical_finite_positive_of_recursion hr, ?_, ?_, ?_⟩
  · simpa only [he] using criticalMoment_normalized_asymptotic
  · simpa only [he] using criticalMoment_uniform_bounds
  · exact ⟨2,fun p => (he p).trans_le (criticalMoment_le_two p)⟩

/-- Finiteness, positivity, exact asymptotic, and uniform critical disk bounds. -/
theorem U3_criticalDisk_of (hr : CriticalFK.S03.E3_3) :
    CriticalFK.S03.U3_criticalDisk :=
  criticalDisk_of_occurrence_recursion hr

end CriticalFK.P75
