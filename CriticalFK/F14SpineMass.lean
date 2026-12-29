import CriticalFK.F14StoppedPointed
import CriticalFK.F14BudgetDecay

namespace CriticalFK.F14
open Real Filter Set
open scoped Topology ENNReal

lemma childBoundaryMoment_bound {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hb : ∀ q : ℕ, (q : ℝ) + 2 ≤ ε * (vertexPotential q).toReal + C) (p : ℕ) :
    childBoundaryMoment p ≤ ENNReal.ofReal ε * vertexPotential p +
      ENNReal.ofReal C * (segmentBudget p + 1 : ℕ) := by
  have he (q : ℕ) : (q : ℝ≥0∞) + 2 ≤ ENNReal.ofReal ε * vertexPotential q + ENNReal.ofReal C := by
    have h := ENNReal.ofReal_le_ofReal (hb q)
    simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ (q : ℝ)) (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (mul_nonneg hε ENNReal.toReal_nonneg) hC,
      ENNReal.ofReal_mul hε, ENNReal.ofReal_toReal (vertexPotential_finite q)] using h
  calc
    _ ≤ ∑' q, (ENNReal.ofReal ε * vertexPotential q + ENNReal.ofReal C) * expectedChildCount p q :=
      ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_right (he q) zero_le
    _ = ENNReal.ofReal ε * vertexPotential p + ENNReal.ofReal C * (∑' q, expectedChildCount p q) := by
      simp_rw [add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left,
        expectedChildCount_pointed]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (expectedChildCount_total_le p) zero_le)

lemma childBoundaryMoment_real_bound {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hb : ∀ q : ℕ, (q : ℝ) + 2 ≤ ε * (vertexPotential q).toReal + C) (p : ℕ) :
    (childBoundaryMoment p).toReal * criticalF p ≤ ε +
      C * (((segmentBudget p : ℝ) + 1) * criticalF p) := by
  have ha : ENNReal.ofReal ε * vertexPotential p ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vertexPotential_finite p)
  have hc : ENNReal.ofReal C * (segmentBudget p + 1 : ℕ) ≠ ⊤ := by finiteness
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha, hc⟩)
    (childBoundaryMoment_bound hε hC hb p)
  rw [ENNReal.toReal_add ha hc, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hε, ENNReal.toReal_ofReal hC, ENNReal.toReal_natCast,
    Nat.cast_add, Nat.cast_one, vertexPotential_toReal] at h
  have hm := mul_le_mul_of_nonneg_right h (criticalF_pos partition_finite p).le
  calc
    _ ≤ (ε * (criticalF p)⁻¹ + C * ((segmentBudget p : ℝ) + 1)) * criticalF p := hm
    _ = _ := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ (criticalF_pos partition_finite p).ne']
      ring

lemma childBoundaryMoment_scaled_tendsto :
    Tendsto (fun p => (childBoundaryMoment p).toReal * criticalF p) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C, hC, hb⟩ := boundary_affine_pointed_bound (half_pos hε)
  have hl := segmentBudget_weight_tendsto.const_mul C
  simp only [mul_zero] at hl
  filter_upwards [hl.eventually (Iio_mem_nhds (half_pos hε))] with p hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg
    (criticalF_pos partition_finite p).le)]
  have h := childBoundaryMoment_real_bound (half_pos hε).le hC hb p
  linarith

lemma mean_volume_scaled_tendsto :
    Tendsto (fun p => (diskMeanVolume p).toReal * criticalF p) atTop (𝓝 (2 : ℝ)) := by
  have he (p : ℕ) : (diskMeanVolume p).toReal * criticalF p =
      2 - criticalF p * ((p : ℝ) + 2) := by
    rw [mean_volume_exact]
    field_simp [(criticalF_pos partition_finite p).ne']
    ring
  simp_rw [he]
  simpa using criticalF_linear_tendsto.const_sub 2

lemma childVolumeMoment_finite (p : ℕ) :
    (∑' q, diskMeanVolume q * expectedChildCount p q) ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤)
    (vertexPotential_finite p))
  rw [← expected_volume_boundary_balance]
  exact le_add_right le_rfl

lemma childVolumeMoment_scaled_tendsto :
    Tendsto (fun p => (∑' q, diskMeanVolume q * expectedChildCount p q).toReal * criticalF p)
      atTop (𝓝 (2 : ℝ)) := by
  have he (p : ℕ) : (∑' q, diskMeanVolume q * expectedChildCount p q).toReal * criticalF p =
      2 - (childBoundaryMoment p).toReal * criticalF p := by
    have h := congrArg ENNReal.toReal (expected_volume_boundary_balance p)
    rw [ENNReal.toReal_add (childVolumeMoment_finite p) (childBoundaryMoment_finite p),
      ENNReal.toReal_mul, ENNReal.toReal_ofNat, vertexPotential_toReal] at h
    have hh := congrArg (fun x => x * criticalF p) h
    rw [mul_assoc, inv_mul_cancel₀ (criticalF_pos partition_finite p).ne', mul_one] at hh
    nlinarith
  simp_rw [he]
  simpa using childBoundaryMoment_scaled_tendsto.const_sub 2

theorem spine_mass_limit : Tendsto (fun p => ∑' q, spineKernel p q) atTop (𝓝 1) := by
  have hr : Tendsto (fun p => (∑' q, spineKernel p q).toReal) atTop (𝓝 (1 : ℝ)) := by
    have h := childVolumeMoment_scaled_tendsto.div mean_volume_scaled_tendsto (by norm_num : (2 : ℝ) ≠ 0)
    simp only [div_self (by norm_num : (2 : ℝ) ≠ 0)] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
    rw [spine_mass_identity p (by omega), ENNReal.toReal_div]
    exact mul_div_mul_right _ _ (criticalF_pos partition_finite p).ne'
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hr
  simpa only [Function.comp_def, ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤) (spine_substochastic _)),
    ENNReal.ofReal_one] using h

end CriticalFK.F14
