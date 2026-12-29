import CriticalFK.P904Assembly
import CriticalFK.P904Transport
import CriticalFK.P904Measure

/-! P904: the area obligation in the closed-record construction. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P904
open S49 P622

theorem pushed_total (v : ValidInput) (c : ClosedCharts v) :
    (((pairDisk v false).2.1 : Measure ℂ).map (S08.closureExtension (c.e false))) univ +
      (((pairDisk v true).2.1 : Measure ℂ).map (S08.closureExtension (c.e true))) univ =
        (v.x.2 : Measure ST3.Sphere) univ := by
  rw [Measure.map_apply (P170.measurable_closureExtension _) MeasurableSet.univ,
    Measure.map_apply (P170.measurable_closureExtension _) MeasurableSet.univ,
    preimage_univ]
  change (v.q.2.1.1.2.1 : Measure ℂ) univ + (v.q.2.1.2.2.1 : Measure ℂ) univ = _
  rw [disk_mass c.first, disk_mass c.second, ← mul_add, area_scale,
    add_comm (mass 2 v.r.core.1), ← v.total,
    ENNReal.inv_mul_cancel v.state.2.1.ne' v.state.2.2.1.ne]
  simp

theorem pushed_area (v : ValidInput) (c : ClosedCharts v) (s : Bool) :
    ((pairDisk v s).2.1 : Measure ℂ).map (S08.closureExtension (c.e s)) =
      (v.x.2 : Measure ST3.Sphere).restrict (S08.sideDomain v.L s) := by
  have hp := chart_avoids_pole v c
  have h := two_restrictions (v.x.2 : Measure ST3.Sphere)
    (((pairDisk v false).2.1 : Measure ℂ).map (S08.closureExtension (c.e false)))
    (((pairDisk v true).2.1 : Measure ℂ).map (S08.closureExtension (c.e true)))
    (P495.sideDomain_open v.simpleLoop hp true).measurableSet
    (P495.sideDomains_twoSides v.simpleLoop hp).disj
    (pushed_le v c false) (pushed_le v c true)
    (pushed_support v c false) (pushed_support v c true) (pushed_total v c)
  cases s
  · exact h.1
  · exact h.2

theorem Gap3_of : CriticalFK.P622.Gap3 :=
  gap3_of_areas pushed_area (fun _ c => disk_mass c.first)

#print axioms Gap3_of
end CriticalFK.P904
