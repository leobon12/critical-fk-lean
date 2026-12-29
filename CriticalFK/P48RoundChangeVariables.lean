import CriticalFK.P48InverseJacobian
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P48
open ST2 S01 P10

theorem chartDomain_ae (f : Sphere ≃ₜ Sphere) (i j : Bool) :
    ∀ᵐ z : ℂ ∂volume, z ∈ chartDomain f i j := by
  apply ae_iff.mpr
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  have hxy : chartPoint i x = chartPoint i y :=
    f.injective ((not_ne_iff.mp hx).trans (not_ne_iff.mp hy).symm)
  have h := congrArg (chartCoordinate i) hxy
  simpa only [chartCoordinate_point] using h

theorem chartRead_image (f : Sphere ≃ₜ Sphere) (i j : Bool) :
    chartRead f i j '' chartDomain f i j = chartDomain f.symm j i := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change f.symm (chartPoint j (chartCoordinate j (f (chartPoint i z)))) ≠ _
    rw [chartPoint_coordinate j hz, f.symm_apply_apply]
    exact chartPoint_ne_pole i z
  · intro hw
    refine ⟨chartRead f.symm j i w, ?_, chartRead_inverse f.symm j i hw⟩
    change f (chartPoint i (chartCoordinate i (f.symm (chartPoint j w)))) ≠ _
    rw [chartPoint_coordinate i hw, f.apply_symm_apply]
    exact chartPoint_ne_pole j w

theorem chartRead_injOn (f : Sphere ≃ₜ Sphere) (i j : Bool) :
    InjOn (chartRead f i j) (chartDomain f i j) := by
  intro z hz w hw he
  rw [← chartRead_inverse f i j hz, ← chartRead_inverse f i j hw, he]

theorem chartRead_det_pos (f : Sphere ≃ₜ Sphere) (hf : SmoothPositiveDiffeomorphism f)
    (i j : Bool) {z : ℂ} (hz : z ∈ chartDomain f i j) :
    0 < (fderiv ℝ (chartRead f i j) z).toLinearMap.det := by
  have h := hf.2.2 (chartPoint i z)
  rw [roundJacobian_chart hf.1 i j hz] at h
  exact (mul_pos_iff_of_pos_left (div_pos (ground_pos _) (ground_pos _))).mp h

theorem round_change_variables (f : Sphere ≃ₜ Sphere)
    (hf : SmoothPositiveDiffeomorphism f) (i j : Bool) (r : ℂ → ℝ) :
    (∫ z, ground z * r z) =
      ∫ z, ground z * roundJacobian f (chartPoint i z) * r (chartRead f i j z) := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (chartDomain_isOpen hf.1.1 i j).measurableSet
    (fun z hz => ((smoothMap_chartAt hf.1 i j hz).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (chartRead_injOn f i j) (fun z => ground z * r z)
  rw [chartRead_image, Measure.restrict_eq_self_of_ae_mem (chartDomain_ae f.symm j i),
    Measure.restrict_eq_self_of_ae_mem (chartDomain_ae f i j)] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards [chartDomain_ae f i j] with z hz
  rw [abs_of_pos (chartRead_det_pos f hf i j hz), roundJacobian_chart hf.1 i j hz]
  simp only [chartJacobian, smul_eq_mul]
  field_simp [ne_of_gt (ground_pos z)]

theorem round_change_variables_integrable (f : Sphere ≃ₜ Sphere)
    (hf : SmoothPositiveDiffeomorphism f) (i j : Bool) (r : ℂ → ℝ) :
    Integrable (fun z => ground z * r z) ↔
      Integrable (fun z => ground z * roundJacobian f (chartPoint i z) * r (chartRead f i j z)) := by
  have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    (chartDomain_isOpen hf.1.1 i j).measurableSet
    (fun z hz => ((smoothMap_chartAt hf.1 i j hz).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (chartRead_injOn f i j) (fun z => ground z * r z)
  rw [chartRead_image] at h
  simp only [IntegrableOn, Measure.restrict_eq_self_of_ae_mem (chartDomain_ae f.symm j i),
    Measure.restrict_eq_self_of_ae_mem (chartDomain_ae f i j)] at h
  rw [h]
  apply integrable_congr
  filter_upwards [chartDomain_ae f i j] with z hz
  rw [abs_of_pos (chartRead_det_pos f hf i j hz), roundJacobian_chart hf.1 i j hz]
  simp only [chartJacobian, smul_eq_mul]
  field_simp [ne_of_gt (ground_pos z)]

end CriticalFK.P48
