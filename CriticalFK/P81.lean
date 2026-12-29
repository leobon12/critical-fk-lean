import CriticalFK.P81Moment
import CriticalFK.P81Laplace
import CriticalFK.P81Weak
import CriticalFK.P81DiskLaw

/-! U3.densityLimit and E3.7. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal

namespace CriticalFK.P81
open S03

/-- U3.densityLimit, p.32. -/
theorem U3_densityLimit_of (h1 : CriticalFK.S03.U3_criticalDisk)
    (h2 : CriticalFK.S03.U3_endpoint) : CriticalFK.S03.U3_densityLimit := by
  intro lam hl
  refine ⟨(threshold_and_mean h2 hl).1, fun u hu => q_limit h2 hl hu, ?_, ratio_limit h1 h2 hl⟩
  obtain ⟨eps, x₀, he, _, hx₀, hgap⟩ := h2.2.2.2.2.2.2.1
  have hgap' : ∀ᶠ p in atTop, |(cut lam p).left| ≤ (1-min eps (1/2))*cStar := by
    filter_upwards [(near_tendsto hl).eventually (Ioo_mem_nhdsLT hx₀)] with p hp
    refine (hgap _ hp).trans (mul_le_mul_of_nonneg_right ?_ P77.cStar_pos.le)
    linarith [min_le_left eps (1/2)]
  obtain ⟨P, hP⟩ := eventually_atTop.mp ((global_bounds h2 hl).and hgap')
  have he1 : min eps (1/2) ≤ 1/2 := min_le_right _ _
  refine ⟨3, min eps (1/2), max P 2, by norm_num, lt_min he (by norm_num), by linarith,
    le_max_right _ _, fun p hp => ?_⟩
  obtain ⟨⟨_, hg, hb⟩, hq⟩ := hP p ((le_max_left _ _).trans hp)
  constructor
  · intro u hu h3 h4
    obtain ⟨h5, h6, _, h7⟩ := hb u hu h3 h4
    exact ⟨h5, h6, h7⟩
  · have h5 := negPart_bound hg (by linarith) hq
    have h6 : 0 ≤ (1-min eps (1/2))^p := pow_nonneg (by linarith) p
    exact h5.trans (by linarith)

/-- E3.7, p.31. -/
theorem E3_7_of (h1 : CriticalFK.S03.U3_densityLimit)
    (h2 : CriticalFK.S03.U3_criticalDisk) : CriticalFK.S03.E3_7 := by
  have hs : 0 < π/sqrt 8 := by positivity
  have hd := disk_probability h2
  have hi := inverse_probability hs
  have hv (p : ℕ) : IsProbabilityMeasure (scaledVolumeLaw p (v p)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).mpr (hd p)
  refine ⟨hd, hi, ?_, fun p => inferInstance, inferInstance, ?_⟩
  · have h := exponential_map hs
    rw [div_pow, sq_sqrt (by norm_num)] at h
    simpa only [div_div] using h
  · apply weak_of_laplace scaled_nonneg (inverse_positive.mono fun y hy => hy.le)
    intro k hk
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    simp only [volume_laplace]
    rw [inverse_laplace hs hk0]
    have he : 2*(π/sqrt 8)*sqrt k = densityThreshold k := by
      have h8 : sqrt 8 = 2*sqrt 2 := by
        rw [show (8:ℝ) = 2^2*2 by norm_num, sqrt_mul (by positivity), sqrt_sq (by norm_num)]
      unfold densityThreshold
      rw [h8, sqrt_div hk0.le]
      field_simp
    rw [he]
    exact (h1 k hk0).2.2.2

end CriticalFK.P81
