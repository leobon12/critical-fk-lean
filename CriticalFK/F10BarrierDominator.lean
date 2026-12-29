import CriticalFK.F10FloorWeights
import CriticalFK.F10SymmetricKernel

/-! An integrable bound uniform in the lattice mesh, including the landing singularity. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

def floorBarrierIntegrand (f : ℕ → ℝ) (lambda : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  floorScaledWeight f N t * symmetricBarrierKernel lambda ((⌊t * N⌋₊ : ℝ) / N)

def barrierDominator (lambda C K t : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator
      (fun t => 2 * C * K + 32 * C * (3 + (1 - t) ^ (-lambda))) t +
    (Ioi (1 : ℝ)).indicator
      (fun t => 8 * C * ((1 + Real.log (t + 1) / Real.log 2) / t ^ 2)) t

theorem barrierDominator_integrable {lambda : ℝ} (hl : lambda < 1) (C K : ℝ) :
    Integrable (barrierDominator lambda C K) := by
  have hp : IntervalIntegrable (fun t : ℝ => t ^ (-lambda)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hm : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-lambda)) volume 0 1 := by
    simpa using (hp.comp_sub_left 1).symm
  have hnear : IntegrableOn
      (fun t : ℝ => 2 * C * K + 32 * C * (3 + (1 - t) ^ (-lambda))) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    exact intervalIntegrable_const.add ((intervalIntegrable_const.add hm).const_mul _)
  have hfar : IntegrableOn (fun t : ℝ => 8 * C *
      ((1 + Real.log (t + 1) / Real.log 2) / t ^ 2)) (Ioi 1) :=
    logarithmic_tail_integrable.const_mul (8 * C)
  exact (hnear.integrable_indicator measurableSet_Ioo).add
    (hfar.integrable_indicator measurableSet_Ioi)

theorem floorBarrierIntegrand_bound (f : ℕ → ℝ) {lambda C K : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C) (hK : 0 ≤ K) (hl : 0 ≤ lambda)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2))
    (hquad : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |symmetricBarrierKernel lambda t| ≤ K * t ^ 2)
    {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    |floorBarrierIntegrand f lambda N t| ≤ barrierDominator lambda C K t := by
  have hw := floorScaledWeight_nonneg f hf (show 2 ≤ N by omega) t
  have hb := floor_scaled_bounds (show 2 ≤ N by omega) ht.le
  rw [floorBarrierIntegrand, abs_mul, abs_of_nonneg hw]
  rcases lt_or_gt_of_ne ht1 with ht1 | ht1
  · have hi : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, ht1⟩
    have hnot : t ∉ Ioi (1 : ℝ) := by simp only [mem_Ioi]; linarith
    simp only [barrierDominator, indicator_of_mem hi, indicator_of_notMem hnot, add_zero]
    have hp : 0 ≤ (1 - t) ^ (-lambda) := Real.rpow_nonneg (by linarith) _
    by_cases hsmall : t ≤ 1 / 2
    · calc
        _ ≤ floorScaledWeight f N t * (K * ((⌊t * N⌋₊ : ℝ) / N) ^ 2) :=
          mul_le_mul_of_nonneg_left (hquad _ hb.1 (hb.2.trans hsmall)) hw
        _ = K * (floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2) := by ring
        _ ≤ K * (2 * C) := mul_le_mul_of_nonneg_left
          (floorScaledWeight_quadratic f henv hC (by omega) ht.le ht1.le) hK
        _ ≤ _ := by nlinarith [mul_nonneg hC (show 0 ≤ 3 + (1 - t) ^ (-lambda) by linarith)]
    · have hmid := floorScaledWeight_middle f hf hC henv hN (lt_of_not_ge hsmall) ht1.le
      have hk : |symmetricBarrierKernel lambda ((⌊t * N⌋₊ : ℝ) / N)| ≤
          3 + (1 - t) ^ (-lambda) := by
        apply (symmetricBarrierKernel_near_bound hl hb.1 (hb.2.trans_lt ht1)).trans
        exact add_le_add le_rfl (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hb.2])
          (neg_nonpos.mpr hl))
      calc
        _ ≤ (32 * C) * (3 + (1 - t) ^ (-lambda)) := mul_le_mul hmid hk (abs_nonneg _) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · have hi : t ∈ Ioi (1 : ℝ) := ht1
    have hnot : t ∉ Ioo (0 : ℝ) 1 := by intro h; linarith [h.2]
    simp only [barrierDominator, indicator_of_notMem hnot, indicator_of_mem hi, zero_add]
    have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hfloor : (1 : ℝ) ≤ (⌊t * N⌋₊ : ℝ) / N := by
      apply (le_div_iff₀ hn).mpr
      simp only [one_mul]
      exact_mod_cast (Nat.le_floor (show (N : ℝ) ≤ t * N by nlinarith))
    have hwlarge := floorScaledWeight_large f hf hC henv (show 2 ≤ N by omega) ht1.le
    have htail : 0 ≤ (1 + Real.log (t + 1) / Real.log 2) / t ^ 2 := by
      positivity [Real.log_nonneg (by linarith : 1 ≤ t + 1), Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    calc
      _ ≤ (4 * C * ((1 + Real.log (t + 1) / Real.log 2) / t ^ 2)) * 2 :=
        mul_le_mul hwlarge (symmetricBarrierKernel_far_bound hl hfloor) (abs_nonneg _) (by positivity)
      _ = _ := by ring

end CriticalFK.F10
