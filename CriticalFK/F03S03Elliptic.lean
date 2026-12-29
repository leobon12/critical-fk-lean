import CriticalFK.F03S03Actual
import CriticalFK.F03SingularInverse
import CriticalFK.F03EllipticEstimates
import CriticalFK.F03MomentRealIdentification

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma S03_sqrt_parameter_mem {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    S03.X * sqrt (1-δ) ∈ Ioo 0 S03.X := by
  have hp : 0 < sqrt (1-δ) := sqrt_pos.mpr (sub_pos.mpr hδ1)
  have hl : sqrt (1-δ) < 1 := by nlinarith [sq_sqrt (sub_pos.mpr hδ1).le]
  exact ⟨mul_pos P77.X_pos hp, by nlinarith [P77.X_pos]⟩

lemma S03_c_sqrt_parameter_sq {δ : ℝ} (hδ : δ < 1) :
    S03.c (S03.X * sqrt (1-δ)) ^ 2 = 8 / (1-δ) := by
  unfold S03.c
  rw [div_pow, mul_pow, mul_pow, P77.X_sq, sq_sqrt (sub_pos.mpr hδ).le]
  norm_num
  ring

lemma S03_singularInverse_real (h : S03.E3_5) :
    ∃ R : ℝ, 0 < R ∧ ∀ δ : ℝ, 0 < δ → δ < R →
      singularInverse (δ : ℂ) = (S03.sigma (S03.X * sqrt (1-δ)) : ℂ) := by
  obtain ⟨R₁, hR₁, hpositive⟩ := singularInverse_positive
  have hε : 0 < π/2 := half_pos pi_pos
  have hεπ : π/2 < π := by linarith [pi_pos]
  obtain ⟨R₂, hR₂, hroot⟩ := sector_eventually_radius (singularInverse_eventually_spec hε hεπ)
  refine ⟨min 1 (min R₁ R₂), lt_min zero_lt_one (lt_min hR₁ hR₂), fun δ hδ hR => ?_⟩
  have hδ1 : δ < 1 := hR.trans_le (min_le_left _ _)
  have hδR₁ := hR.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδR₂ := hR.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hx := S03_sqrt_parameter_mem hδ hδ1
  have ha := S03_actual_of_elliptic h hx.1 hx.2
  have hz : (δ : ℂ) ∈ smallSector (π/2) R₂ := by
    refine ⟨positiveReal_sector hεπ hδ, ?_⟩
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ] using hδR₂
  exact singularInverse_endpoint_ratio ha.A_pos ha.lt (P77.c_pos hx.1) ha.mean ha.norm
    hδ1 (S03_c_sqrt_parameter_sq hδ1) (hroot _ hz) (hpositive δ hδ hδR₁)

/-- Uniform slit-sector estimates and the single glued inverse, identified
with the actual selected real branch by strict monotonicity. -/
theorem U3_elliptic_of (h : S03.E3_5) : S03.U3_elliptic := by
  refine ⟨?_, complexJminus_sector_equivalent, complexJminus_deriv_sector_equivalent,
    singularInverse, ?_, singularInverse_equivalent, singularInverse_deriv_equivalent,
    S03_singularInverse_real h⟩
  · intro ε hε hεπ
    refine ⟨⟨1, zero_lt_one, ?_, ?_⟩, complexJplus_sector_limit ε,
      complexJplus_deriv_bigO hε hεπ⟩
    · intro z hz
      exact (complexJplus_hasDerivAt (slitSector_subset_slitPlane hε hz.1)).differentiableAt.differentiableWithinAt
    · intro z hz
      exact (complexJminus_hasDerivAt (slitSector_subset_slitPlane hε hz.1)).differentiableAt.differentiableWithinAt
  · intro ε hε hεπ
    obtain ⟨R, hR, hs⟩ := sector_eventually_radius
      ((singularInverse_eventually_spec hε hεπ).and (singularInverse_eventually_hasDerivAt hε hεπ))
    refine ⟨R, hR, fun z hz => (hs z hz).2.differentiableAt.differentiableWithinAt, ?_⟩
    intro z hz
    exact ⟨(hs z hz).1.map_eq, (hs z hz).1.deriv_ne⟩

end CriticalFK.F03
