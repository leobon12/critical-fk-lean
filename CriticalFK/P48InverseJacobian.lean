import CriticalFK.P48SphereSmooth

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartRead_inverse (f : Sphere ≃ₜ Sphere) (i j : Bool) {z : ℂ}
    (hz : f (chartPoint i z) ≠ chartPole j) :
    chartRead f.symm j i (chartRead f i j z) = z := by
  unfold chartRead
  rw [chartPoint_coordinate j hz, f.symm_apply_apply, chartCoordinate_point]

theorem roundJacobian_inverse (f : Sphere ≃ₜ Sphere)
    (hf : SmoothSphereMap f) (hi : SmoothSphereMap f.symm) (x : Sphere) :
    roundJacobian f.symm (f x) * roundJacobian f x = 1 := by
  let i := chartIndex x
  let j := chartIndex (f x)
  let z := chartCoordinate i x
  let w := chartCoordinate j (f x)
  have hx : chartPoint i z = x := chartPoint_chartCoordinate x
  have hy : chartPoint j w = f x := chartPoint_chartCoordinate (f x)
  have hz : f (chartPoint i z) ≠ chartPole j := by rw [hx]; exact ne_chartPole_chartIndex (f x)
  have hw : f.symm (chartPoint j w) ≠ chartPole i := by
    rw [hy, f.symm_apply_apply]
    exact ne_chartPole_chartIndex x
  have hzw : chartRead f i j z = w := by unfold chartRead; rw [hx]
  have hwz : chartRead f.symm j i w = z := by unfold chartRead; rw [hy, f.symm_apply_apply]
  have hA := (smoothMap_chartAt hf i j hz).differentiableAt (by simp)
  have hB := (smoothMap_chartAt hi j i hw).differentiableAt (by simp)
  have hB' := hB
  rw [← hzw] at hB'
  have he : (fun a : ℂ => a) =ᶠ[𝓝 z] fun a => chartRead f.symm j i (chartRead f i j a) := by
    filter_upwards [(chartDomain_isOpen hf.1 i j).mem_nhds hz] with a ha
    exact (chartRead_inverse f i j ha).symm
  have hder := (hB'.hasFDerivAt.comp z hA.hasFDerivAt).congr_of_eventuallyEq he
  have hAB : (fderiv ℝ (chartRead f.symm j i) w).comp (fderiv ℝ (chartRead f i j) z) =
      ContinuousLinearMap.id ℝ ℂ := by
    rw [← hzw]
    exact hder.unique (hasFDerivAt_id z)
  have hdet := congrArg (fun T : ℂ →L[ℝ] ℂ => T.toLinearMap.det) hAB
  change LinearMap.det (_ ∘ₗ _) = LinearMap.det (LinearMap.id) at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  have hJ : roundJacobian f x = ground w / ground z *
      (fderiv ℝ (chartRead f i j) z).toLinearMap.det := by
    rw [← hx, roundJacobian_chart hf i j hz]
    change ground (chartRead f i j z) / ground z * _ = _
    rw [hzw]
  have hI : roundJacobian f.symm (f x) = ground z / ground w *
      (fderiv ℝ (chartRead f.symm j i) w).toLinearMap.det := by
    rw [← hy, roundJacobian_chart hi j i hw]
    change ground (chartRead f.symm j i w) / ground w * _ = _
    rw [hwz]
  rw [hJ, hI]
  field_simp [ne_of_gt (ground_pos z), ne_of_gt (ground_pos w)]
  nlinarith [hdet]

theorem smoothPositiveDiffeomorphism_symm (f : Sphere ≃ₜ Sphere)
    (hf : SmoothPositiveDiffeomorphism f) : SmoothPositiveDiffeomorphism f.symm := by
  refine ⟨hf.2.1, hf.1, fun y => ?_⟩
  have h := roundJacobian_inverse f hf.1 hf.2.1 (f.symm y)
  rw [f.apply_symm_apply] at h
  exact (mul_pos_iff_of_pos_right (hf.2.2 (f.symm y))).mp (h ▸ zero_lt_one)

end CriticalFK.P48
