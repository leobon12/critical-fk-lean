import CriticalFK.F14SpineDefect
import CriticalFK.F14LogRegularization

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma spine_log_drift_transfer :
    ∀ᶠ p : ℕ in atTop,
      (∑' q, (spineKernel p q).toReal * log ((q : ℝ) / p)) =
        spineScale p * (∑' q, (pointedSpineKernel p q).toReal * log ((q : ℝ) / p)) -
          ∑' q, spineDefect p q * log ((q : ℝ) / p) := by
  obtain ⟨C, hC, hb⟩ := pointed_quarter_exponential_moment
  filter_upwards [hb, spineDefect_bound, eventually_ge_atTop 1] with p hp hd hp1
  have hs := weighted_exponential_absolute_summable hC.ne hp
  have h₂ := (weighted_exponential_second_bound hC.ne hp).1
  have hn (q : ℕ) := spineDefect_nonneg (p := p) (by omega) q
  have hb₂ (q : ℕ) : spineDefect p q * log ((q : ℝ) / p) ^ 2 ≤
      2 * ((pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) := by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hd q) (sq_nonneg _)
  have hd₂ := Summable.of_nonneg_of_le (fun q => mul_nonneg (hn q) (sq_nonneg _)) hb₂ (h₂.mul_left 2)
  have hds := (small_mass_test_bound (spineDefect p) (fun q => log ((q : ℝ) / p))
    hn (spineDefect_summable p) hd₂ (by norm_num : (0 : ℝ) < 1)).1
  have he (q : ℕ) : (spineKernel p q).toReal * log ((q : ℝ) / p) =
      spineScale p * ((pointedSpineKernel p q).toReal * log ((q : ℝ) / p)) -
        spineDefect p q * log ((q : ℝ) / p) := by unfold spineDefect; ring
  simp_rw [he]
  rw [(hs.mul_left _).tsum_sub hds, tsum_mul_left]

theorem spine_log_drift :
    Tendsto (fun p => ∑' q : ℕ, (spineKernel p q).toReal * log ((q : ℝ) / p))
      atTop (𝓝 0) := by
  have h := (spineScale_tendsto.mul pointed_log_drift).sub spineDefect_log_tendsto
  simp only [mul_zero, sub_zero] at h
  exact h.congr' (spine_log_drift_transfer.mono fun _ hp => hp.symm)

end CriticalFK.F14
