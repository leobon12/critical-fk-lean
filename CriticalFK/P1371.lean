import CriticalFK.P1371Nested
import CriticalFK.P1371Data

/-! P1371: the child error envelope, `CriticalFK.P1317.Gap1`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1371
open S10 P801 P1018 P1065 P1246 P1317

/-- The constant of the averaged bound, as a multiple of the small parameter. -/
theorem kap_eq {t : ℝ} (ht : 0 < t) :
    P25.kap t t⁻¹ = ENNReal.ofReal ((4 + 4 * Real.exp (Real.log 48 / 2)) * t) := by
  rw [P25.kap, inv_inv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
    (by positivity)]
  congr 1; ring

/-- **The child error envelope.** -/
theorem Gap1_of : CriticalFK.P1317.Gap1 := by
  intro d P ℛ g v 𝒰 g' v' hm hu i k m
  have hb := hm.isBase
  have hP := hb.probability
  have D := cell_data hm hu i
  refine ⟨fun a j => JT k m (Hit d i) (d.G ∩ Hit d i) (selectedCell d i) d.other d.oside
      (selectedHeight d i) (fun p => P1187.value (g' p.1) p.2)
      ((rationalPoint i - rationalPoint k)⁻¹ + P1209.lft m) (P25.dn a) (P25.dn a)⁻¹ (P25.rn j),
    ⟨fun a j => @measurable_JT d.Ω d.child 𝒰 d.mΩ P _ _ _ _ _ _ _ _ _ _ D k m _ _ _ _,
      4 + 4 * Real.exp (Real.log 48 / 2), by positivity, fun a j => ?_⟩, ?_⟩
  · rw [← kap_eq (P25.dn_pos a)]
    exact @bound_JT d.Ω d.child 𝒰 d.mΩ P hP _ _ _ _ _ _ _ _ _ _ D k m _ _ (P25.dn_pos a) _ _
      (P25.rn_lt j)
  · filter_upwards [hb.valid, hb.layer, selectedCell_eq hb, selectedHeight_eq hb, hm.valid, hu.mean]
      with ω hv hl h1 h2 hV hmean hG n X u hX hk a j
    have hz : pt (rationalPoint i) ∈ X.side u := by
      have h := hX.2.1
      change rationalPoint i ∈ points (sideWindow X u) at h
      rwa [P206.points_side] at h
    have hA : ω ∈ Hit d i := by
      show rationalPoint i ∈ points (d.childOpen ω)
      rw [hl.1]; exact child_le hX.1 hX.2.1
    obtain ⟨m1, m2⟩ := hmean hG
    have h := JT_eq (A₀ := Hit d i) (G := d.G ∩ Hit d i) (S := selectedCell d i) (W₂ := d.other)
      (s₂ := d.oside) (c := selectedHeight d i) (r := fun p => P1187.value (g' p.1) p.2)
      (f := v' ω) (z := rationalPoint i) (t := P25.dn a) (ρ := P25.rn j) (n := m) hA ⟨hG, hA⟩
      (hv.1.1 X ⟨n, hX.1.1⟩).1 (hV hG) (h1 n X u hX.1 i hz) hk
      fun y hy => P1187.value_eq le_top m1 m2 (inf_le_inf_right _ (cell_le d i ω) hy)
    rw [h2 n X u hX.1 i hz] at h
    exact h.ge

#print axioms Gap1_of

end CriticalFK.P1371
