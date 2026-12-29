import CriticalFK.S45StatementsCurve
import CriticalFK.P294Volume

/-!
# P300, part 1: box dimension below 2 gives area zero

`areaOfDim : S45.AreaOfDim`, no hypotheses. Near each point of `Ω` take a compact neighbourhood `K ⊆ Ω`; the area of the
`r`-neighbourhood of `c ∩ K` is at most `C' r^(2-d)` (`P294.volume_thickening_le`), and `r → 0`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology InteractingSLE.Dimension
open scoped ENNReal

namespace CriticalFK.P300

/-- A bounded set whose box count has an exponent below 2 has area zero. -/
theorem volume_eq_zero_of_count {A : Set ℂ} (hA : Bornology.IsBounded A) {C d : ℝ} (hd : d < 2)
    (h : ∀ᶠ n : ℕ in atTop, (dyadicCount n A : ℝ) ≤ C * ((2 : ℝ) ^ n) ^ d) : volume A = 0 := by
  have h' : ∀ᶠ n : ℕ in atTop, (dyadicCount n A : ℝ) ≤ max C 0 * ((2 : ℝ) ^ n) ^ d := by
    filter_upwards [h] with n hn
    exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨C', -, r₀, hr₀, hv⟩ := P294.volume_thickening_le hA (le_max_right C 0) hd h'
  have h0 : Tendsto (fun r : ℝ => C' * r ^ (2 - d)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => r ^ (2 - d)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuousAt_rpow_const 0 (2 - d) (Or.inr (by linarith))).tendsto
      rwa [Real.zero_rpow (by linarith)] at this
    simpa using (h1.const_mul C').mono_left nhdsWithin_le_nhds
  have h2 := ENNReal.tendsto_ofReal h0
  rw [ENNReal.ofReal_zero] at h2
  refine nonpos_iff_eq_zero.1 (ge_of_tendsto h2 ?_)
  filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
  exact (measure_mono (self_subset_thickening hr.1 A)).trans (hv r hr)

/-- **Box dimension below 2 gives area zero.** -/
theorem areaOfDim : CriticalFK.S45.AreaOfDim := by
  intro Ω c hΩ hd
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨K, hK, hxK, hKΩ⟩ := exists_compact_subset hΩ hx.2
  obtain ⟨d, hd2, C, hC⟩ := hd K hKΩ hK
  refine ⟨c ∩ K, ?_, volume_eq_zero_of_count (hK.isBounded.subset inter_subset_right) hd2 hC⟩
  exact inter_mem (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 hxK))

end CriticalFK.P300
