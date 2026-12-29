import CriticalFK.P384Kernel
import CriticalFK.F14SecondLower
import CriticalFK.F14SpineDrift
import CriticalFK.P390VisitTail

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.P391
open S19 F14

lemma logMoment_eq (p j : ℕ) : logMoment K p j =
    ∑' q : ℕ, (spineKernel p q).toReal * Real.log ((q : ℝ) / p) ^ j := by
  unfold logMoment
  simp only [P384.K_eq]
  apply tsum_pnat_eq_tsum_of_eq_zero (f := fun q : ℕ =>
    (spineKernel p q).toReal * Real.log ((q : ℝ) / p) ^ j)
  rw [← P384.K_eq, P384.K_zero, ENNReal.toReal_zero, zero_mul]

lemma expMoment_eq (p : ℕ) (a : ℝ) : expMoment K p a =
    ∑' q : ℕ, spineKernel p q * ENNReal.ofReal (Real.exp (a * |Real.log ((q : ℝ) / p)|)) := by
  rw [P390.tsum_nat_pnat]
  simp only [← P384.K_eq, P384.K_zero, zero_mul, zero_add]
  rfl

/-- The finished code-spine estimates transfer to the exact map-volume kernel. -/
lemma kernel_contract : LogKernelContract K := by
  have hk := P384.U10_5_kernel_of
  refine ⟨hk.2.1, hk.2.2.1, ?_, ?_, ?_⟩
  · have h := spine_mass_limit
    have he (p : ℕ) : logMoment K p 0 = (∑' q, spineKernel p q).toReal := by
      rw [logMoment_eq]
      simp only [pow_zero, mul_one]
      exact (ENNReal.tsum_toReal_eq (fun q => ENNReal.ne_top_of_tsum_ne_top
        ((spine_substochastic p).trans_lt ENNReal.one_lt_top).ne q)).symm
    simp only [he]
    simpa only [Function.comp_def, ENNReal.toReal_one] using (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h
  · simpa only [logMoment_eq, pow_one] using spine_log_drift
  · obtain ⟨c, C, hc, hcC, hm⟩ := spine_log_second_moment
    obtain ⟨a, ha, E, hE, he⟩ := spine_log_exponential_moment
    refine ⟨a, c, max C E.toReal, ha, hc, hcC.trans (le_max_left _ _), ?_⟩
    filter_upwards [hm, he] with p hp hq
    refine ⟨by simpa only [logMoment_eq] using hp.1,
      (by simpa only [logMoment_eq] using hp.2.trans (le_max_left C E.toReal)), ?_⟩
    rw [expMoment_eq]
    exact hq.trans ((ENNReal.ofReal_toReal hE.ne).symm.le.trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)))

end CriticalFK.P391
