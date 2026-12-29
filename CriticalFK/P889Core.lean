import CriticalFK.P719Plan
import CriticalFK.P726Geometry
import CriticalFK.P613Depth

/-! Finite depth and positive area for the eligible disk loops. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P889
open S49 ST3 P719

theorem inside_open (L : Loop) : IsOpen (inside L) :=
  ((P170.isOpen_inner L).preimage OnePoint.continuous_coe).sdiff isClosed_singleton

theorem inside_nonempty {L : Loop} (h0 : S08.surroundsZero L) :
    (inside L).Nonempty := by
  have ho : IsOpen (flat (loopInterior L)) :=
    (P170.isOpen_inner L).preimage OnePoint.continuous_coe
  exact ((infinite_of_mem_nhds (0 : ℂ) (ho.mem_nhds h0)).sdiff
    (finite_singleton 0)).nonempty

theorem loopArea_pos {y : Core} (hy : P47.CriticalGood y.1)
    {i : Occurrence y.2} (hi : Eligible y i) :
    0 < loopArea y (occurrenceLoop i) := by
  rw [loopArea, P291.area_two]
  exact hy.2.1.2.2 _ (inside_open _) (P626.disk_inside_subset hi.1 hi.2.1)
    (inside_nonempty hi.2.2)

theorem core_geometry : CoreGeometry := by
  intro l hl
  have hg : ∀ᵐ y ∂coreLaw l, P47.CriticalGood y.1 :=
    Measure.quasiMeasurePreserving_fst.ae (P626.discLaw_good hl)
  have hΓ : ∀ᵐ y ∂coreLaw l, y.2.IsSimpleDisjoint ∧
      ∀ i : Occurrence y.2, (occurrenceLoop i).trace ⊆ S43.disk 1 :=
    Measure.quasiMeasurePreserving_snd.ae (P726.nest_geometry P201.U6_1a_new)
  filter_upwards [hg, hΓ] with y hy hΓ
  intro i hi
  refine ⟨?_, loopArea_pos hy hi⟩
  apply P613.depth_ne_top (K := Metric.closedBall (0 : ℂ) 1)
    (isCompact_closedBall _ _) hΓ.1.1
  · intro j z hz
    obtain ⟨w, hw, rfl⟩ := hΓ.2 j hz
    exact ⟨w, Metric.ball_subset_closedBall hw, rfl⟩
  · exact hi.2.2
  · exact fun hp => OnePoint.infty_notMem_image_coe (hi.2.1 hp)

end CriticalFK.P889

#print axioms CriticalFK.P889.core_geometry
