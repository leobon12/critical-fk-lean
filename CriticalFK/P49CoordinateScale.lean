import CriticalFK.P49StateMeasurable

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P49
open ST2 S01

theorem scalarPlane_smul (c : ℝ) (H : HMinusOne) :
    scalarPlane (c • H) = c • scalarPlane H := by
  ext φ
  rw [ST2.scalarPlane_spec (c • H) φ]
  change c * H _ = c * scalarPlane H φ
  rw [ST2.scalarPlane_spec H φ]

theorem localField_scale (c q : ℝ) (H : HMinusOne) :
    localField (c * q) (c • H) = c • localField q H := by
  ext φ
  rw [P10.localField_apply, scalarPlane_smul]
  change c * scalarPlane H φ + _ = c * localField q H φ
  rw [P10.localField_apply, mul_add, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem restrictField_smul (U : Window) (h : PlaneField) (c : ℝ) :
    restrictField U (c • h) = c • restrictField U h := by
  ext φ
  rw [Lib.N2_3R.restrictField_apply le_top]
  change c * h _ = c * restrictField U h φ
  rw [Lib.N2_3R.restrictField_apply le_top]

theorem fieldTransform_scale {q : ℝ} {f : Sphere ≃ₜ Sphere}
    {h k : PlaneField} (hf : FieldTransform q f h k) (c : ℝ) :
    FieldTransform (c * q) f (c • h) (c • k) := by
  intro U V ψ hc he φ
  obtain ⟨ρ, hs, hj, hv⟩ := hf U V ψ hc he φ
  refine ⟨ρ, hs, hj, ?_⟩
  rw [restrictField_smul, restrictField_smul]
  change c * restrictField V h φ = c * restrictField U k ρ + _
  rw [hv, mul_add, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem recoordinate_scale (c q : ℝ) (H : HMinusOne) (f : Sphere ≃ₜ Sphere)
    (hf : IsMobius f) :
    c • recoordinate q H f = recoordinate (c * q) (c • H) f := by
  apply recoordinate_unique _ _ _ hf
  rw [localField_scale, localField_scale]
  exact fieldTransform_scale (recoordinate_spec q H f hf) c

theorem recoordinate_from_two (q : ℝ) (hq : q ≠ 0) (H : HMinusOne)
    (f : Sphere ≃ₜ Sphere) (hf : IsMobius f) :
    recoordinate q H f = (q / 2) • recoordinate 2 ((2 / q) • H) f := by
  rw [recoordinate_scale _ _ _ _ hf, smul_smul]
  have hc : q / 2 * (2 / q) = 1 := by field_simp
  rw [hc, one_smul]
  congr 1
  ring

end CriticalFK.P49
