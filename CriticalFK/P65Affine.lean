import CriticalFK.P65Coordinates
import CriticalFK.P11SphereRule
import CriticalFK.P11AreaTransport
import MoT.S03J1D

/-! Affine coordinate changes of fields and their area measures. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P65
open ST2 MoT MoT.Anc

def affineMap (a b : ℂ) (ha : a ≠ 0) : Sphere ≃ₜ Sphere :=
  (P10.exists_frac a b 0 1 (by simpa using ha)).choose

theorem affineMap_mobius (a b : ℂ) (ha : a ≠ 0) : IsMobius (affineMap a b ha) :=
  ⟨a, b, 0, 1, by simpa using ha, (P10.exists_frac a b 0 1 (by simpa using ha)).choose_spec⟩

theorem affineMap_pt (a b : ℂ) (ha : a ≠ 0) (z : ℂ) :
    affineMap a b ha (pt z) = pt (a * z + b) := by
  rw [show affineMap a b ha (pt z) = fractional a b 0 1 (pt z) from
    (P10.exists_frac a b 0 1 (by simpa using ha)).choose_spec _]
  simp [fractional, pt]

theorem affineMap_pole (a b : ℂ) (ha : a ≠ 0) : affineMap a b ha pole = pole := by
  rw [show affineMap a b ha pole = fractional a b 0 1 pole from
    (P10.exists_frac a b 0 1 (by simpa using ha)).choose_spec _]
  simp [fractional, pole]

theorem affine_chg (γ : ℝ) (H : HMinusOne) (a b : ℂ) (ha : a ≠ 0) :
    localField (QGamma γ) (recoordinate (QGamma γ) H (affineMap a b ha)) =
      chg γ ⊤ (Sk03.simil a b) (localField (QGamma γ) H) := by
  simpa only [Lib.N21_2.restrictField_self] using
    recoordinate_chg γ H (affineMap a b ha) (affineMap_mobius a b ha)
      (S03J1.conf_top ha b) (fun z _ => affineMap_pt a b ha z)

theorem affine_regular {γ : ℝ} {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (a b : ℂ) (ha : a ≠ 0) :
    ∃ H : HMinusOne, localField (QGamma γ) H = chg γ ⊤ (Sk03.simil a b) h := by
  obtain ⟨H, rfl⟩ := hr
  exact ⟨_, affine_chg γ H a b ha⟩

theorem affine_rule {γ : ℝ} {h : PlaneField} (hh : AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) : AreaRule γ ⊤ (chg γ ⊤ (Sk03.simil a b) h) :=
  MoT.Pf.S23_I1r.rule_chart hh (S03J1.conf_top ha b)
    (by unfold S03J1.inv; fun_prop) (S03J1.inv_simil ha b) (S03J1.simil_inv ha b)

theorem planeArea_affine {γ : ℝ} {h : PlaneField} (hh : AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    planeArea γ (chg γ ⊤ (Sk03.simil a b) h) =
      (planeArea γ h).map (S03J1.inv a b) := by
  have hk := affine_rule hh a b ha
  rw [P11.planeArea_eq_of_limit hk.readings.limit (hk.readings.diffuse.1 0),
    P11.planeArea_eq_of_limit hh.readings.limit (hh.readings.diffuse.1 0)]
  ext B hB
  rw [Measure.map_apply (by unfold S03J1.inv; fun_prop) hB,
    hh.readings.chart ⊤ _ (S03J1.conf_top ha b) B (subset_univ _) hB]
  congr 1
  exact congrFun (image_eq_preimage_of_inverse
    (S03J1.inv_simil ha b) (S03J1.simil_inv ha b)) B

theorem originalArea_affine {γ : ℝ} {h : PlaneField} (hh : AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    originalArea γ (chg γ ⊤ (Sk03.simil a b) h) =
      (originalArea γ h).map (affineMap a b ha).symm := by
  unfold originalArea
  rw [planeArea_affine hh a b ha,
    Measure.map_map P11.measurable_pt (by unfold S03J1.inv; fun_prop),
    Measure.map_map (affineMap a b ha).symm.continuous.measurable P11.measurable_pt]
  congr 1
  funext z
  apply (affineMap a b ha).injective
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply, affineMap_pt]
  exact congrArg pt (S03J1.simil_inv ha b z)

theorem area_total_affine {γ : ℝ} {h : PlaneField} (hh : AreaRule γ ⊤ h)
    (a b : ℂ) (ha : a ≠ 0) :
    planeArea γ (chg γ ⊤ (Sk03.simil a b) h) univ = planeArea γ h univ := by
  rw [planeArea_affine hh a b ha,
    Measure.map_apply (by unfold S03J1.inv; fun_prop) MeasurableSet.univ, preimage_univ]

theorem state_affine {γ : ℝ} {h : PlaneField}
    (hr : ∃ H : HMinusOne, localField (QGamma γ) H = h)
    (a b : ℂ) (ha : a ≠ 0) {p : Fin 3 → Sphere} (hp : DistinctMarks p) :
    subcriticalState γ (chg γ ⊤ (Sk03.simil a b) h, p) =
      subcriticalState γ (h, fun i => affineMap a b ha (p i)) := by
  obtain ⟨H, rfl⟩ := hr
  rw [← affine_chg γ H a b ha]
  exact state_recoordinate γ H _ (affineMap_mobius a b ha) hp

end CriticalFK.P65
