import CriticalFK.P38Dilation
import CriticalFK.P38ConformalReadout

/-! Scaling covariance of the S43 law on round disks. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open SupercriticalConformalCovariance
open scoped Classical

namespace CriticalFK.P38
open ST3

def roundWindow (r : ℝ) : Window := ⟨Metric.ball (0 : ℂ) r, Metric.isOpen_ball⟩

theorem onSphere_roundWindow (r : ℝ) : onSphere (roundWindow r) = S43.disk r := rfl

theorem isRegion_roundWindow {r : ℝ} (hr : 0 < r) :
    IsRegion (onSphere (roundWindow r)) :=
  ⟨P202.isOpen_onSphere _, (Metric.isConnected_ball hr).image _
    OnePoint.continuous_coe.continuousOn⟩

theorem round_dilation_bijection {a r : ℝ} (ha : 0 < a) :
    IsConformalBijection (fun z : ℂ => (a : ℂ) * z)
      (roundWindow r) (roundWindow (a * r)) := by
  refine ⟨(differentiable_id.const_mul (a : ℂ)).differentiableOn, ?_, ?_, ?_⟩
  · intro z hz
    change (a : ℂ) * z ∈ Metric.ball 0 (a * r)
    change z ∈ Metric.ball 0 r at hz
    simpa only [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ha.le, mul_lt_mul_iff_right₀ ha] using hz
  · intro z _ w _ he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') he
  · intro z hz
    change z ∈ Metric.ball 0 (a * r) at hz
    refine ⟨z / (a : ℂ), ?_, ?_⟩
    · change z / (a : ℂ) ∈ Metric.ball 0 r
      simp only [Metric.mem_ball, dist_zero_right, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ha.le, div_lt_iff₀ ha]
      simpa only [Metric.mem_ball, dist_zero_right, mul_comm a r] using hz
    · field_simp [Complex.ofReal_ne_zero.2 ha.ne']

theorem round_dilation_uniformization {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsUniformization (dilationSphere a ha)
      (onSphere (roundWindow r)) (onSphere (roundWindow (a * r))) := by
  have he : (fun x : Sph => atInfinity (fun z : ℂ => (a : ℂ) * z) x) =
      dilationSphere a ha := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact (dilationSphere_some a ha z).symm
  rw [← he]
  exact sphereUniformization_of_plane (isRegion_roundWindow hr) (round_dilation_bijection ha)

theorem roundWindow_boundedDisk {r : ℝ} (hr : 0 < r) : S43.BoundedDisk (roundWindow r) := by
  refine ⟨⟨dilationSphere r hr, ?_⟩, Metric.isBounded_ball⟩
  change IsUniformization (dilationSphere r hr)
    (onSphere (roundWindow 1)) (onSphere (roundWindow r))
  simpa only [mul_one] using round_dilation_uniformization hr (show (0 : ℝ) < 1 by norm_num)

theorem s43_roundDisk_scale (h : S43.U6_1a) {r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsNestedCLE4In (S43.disk r) ν) :
    S43.IsNestedCLE4In (S43.disk (a * r)) (ν.map (mapCollection (dilationSphere a ha))) :=
  s43_nestedDisk_conformal h (roundWindow r) (roundWindow (a * r))
    (roundWindow_boundedDisk hr) (roundWindow_boundedDisk (mul_pos ha hr))
    (dilationSphere a ha) (round_dilation_uniformization ha hr) ν hν

theorem s43_roundDisk_ratio (h : S43.U6_1a) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {ν μ : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk r) ν)
    (hμ : S43.IsNestedCLE4In (S43.disk s) μ) :
    ν.map (mapCollection (dilationSphere (s / r) (div_pos hs hr))) = μ := by
  apply s43_disk_law_unique _ hμ
  simpa only [div_mul_cancel₀ _ hr.ne'] using s43_roundDisk_scale h hr (div_pos hs hr) hν

#print axioms roundWindow_boundedDisk
#print axioms s43_roundDisk_ratio

end CriticalFK.P38
