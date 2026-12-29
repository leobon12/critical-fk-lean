import CriticalFK.F03BoundaryContinuity
import CriticalFK.F03FullSlitDelta

noncomputable section
open Real MeasureTheory Filter Set Metric
open scoped Topology

namespace CriticalFK.F03

lemma slitPlane_mem_slitSector_zero {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    z ∈ slitSector 0 := by
  refine ⟨Complex.slitPlane_ne_zero hz, ?_⟩
  rw [sub_zero, abs_lt]
  exact ⟨Complex.neg_pi_lt_arg _, (lt_or_eq_of_le (Complex.arg_le_pi z)).resolve_right
    (Complex.slitPlane_arg_ne_pi hz)⟩

lemma negative_axis_radial_difference_bound {R A : ℝ} (hA : A < 0) (hAR : |A| < R)
    (hb : ∀ z ∈ smallSector 0 R, ‖complexJminus z - complexJminus (‖z‖ : ℂ)‖ ≤ 4 * π) :
    ‖complexJminus (A : ℂ) - complexJminus ((|A| : ℝ) : ℂ)‖ ≤ 4 * π := by
  let v := fun y : ℝ => (A : ℂ) + (y : ℂ) * Complex.I
  have hv : Tendsto v (𝓝[>] 0) (𝓝 (A : ℂ)) := by
    have hc : Continuous v := by dsimp [v]; fun_prop
    simpa only [v, Complex.ofReal_zero, zero_mul, add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hn : Tendsto (fun y => ‖v y‖) (𝓝[>] 0) (𝓝 |A|) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hv.norm
  have hn' : Tendsto (fun y => (‖v y‖ : ℂ)) (𝓝[>] 0) (𝓝 ((|A| : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hn
  have hm := (complexJminus_hasDerivAt (Or.inl (abs_pos.mpr hA.ne))).continuousAt.tendsto.comp hn'
  have hl := ((complexJminus_tendsto_negative_upper hA).sub hm).norm
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, hn.eventually (eventually_lt_nhds hAR)] with y hy hnorm
  apply hb
  refine ⟨slitPlane_mem_slitSector_zero (Or.inr ?_), ?_⟩
  · have him : (v y).im = y := by simp [v]
    rw [him]
    exact hy.ne'
  · simpa only [Metric.mem_ball, dist_zero_right] using hnorm

/-- The logarithmic remainder remains bounded at the principal upper boundary value. -/
lemma complexJminus_full_plane_radial_difference_bounded :
    ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖complexJminus z - complexJminus (‖z‖ : ℂ)‖ ≤ 4 * π := by
  obtain ⟨R, hR, hb⟩ := sector_eventually_radius complexJminus_full_radial_difference_bounded
  have hball : ∀ᶠ z : ℂ in 𝓝 0, ‖z‖ < R := by
    have hm : ∀ᶠ z : ℂ in 𝓝 0, z ∈ ball 0 R := Metric.ball_mem_nhds (0 : ℂ) hR
    filter_upwards [hm] with z hz
    simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hr : ∀ᶠ z : ℂ in 𝓝[≠] 0, ‖z‖ < R := hball.filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hr] with z hz hnorm
  by_cases hslit : z ∈ Complex.slitPlane
  · exact hb z ⟨slitPlane_mem_slitSector_zero hslit, by simpa using hnorm⟩
  · have hnslit : z.re ≤ 0 ∧ z.im = 0 := by
      change ¬ (0 < z.re ∨ z.im ≠ 0) at hslit
      push Not at hslit
      exact hslit
    have he : z = (z.re : ℂ) := by
      apply Complex.ext <;> simp [hnslit.2]
    have hneg : z.re < 0 := by
      rcases hnslit.1.lt_or_eq with h | h
      · exact h
      · have hz0 : z = 0 := by rw [he, h, Complex.ofReal_zero]
        exact False.elim (hz hz0)
    have hnz : ‖z‖ = |z.re| := by
      conv_lhs => rw [he]
      rw [Complex.norm_real, Real.norm_eq_abs]
    have hR' : |z.re| < R := by rwa [hnz] at hnorm
    have h := negative_axis_radial_difference_bound hneg hR' hb
    rw [hnz]
    convert! h using 1
    rw [he]
    simp only [Complex.ofReal_re]

end CriticalFK.F03
