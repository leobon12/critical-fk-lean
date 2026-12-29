import CriticalFK.P1284Transfer

noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1284
open I01 S03 S08 P490 P506

theorem bridge_inheritance : BridgeInheritance := by
  intro n M T D E hper hT h
  obtain ⟨e, hj, hd, he, hdc, hec, hdp, hep⟩ := h
  have hj' := active_join hT.injective hj
  have hsd := bridge_sub_left hj' hper
  have hse := bridge_sub_right hj' hper
  refine ⟨geometry_of_sub hT _ hsd hd ?_ ?_,
    geometry_of_sub hT _ hse he ?_ ?_,
    cell_of_sub _ hsd hd ?_, cell_of_sub _ hse he ?_⟩
  · intro a
    simp only [hd]
    exact bridge_turn_left (s := fun b => sideOrigin M (T.dart b)) hj' hT.turn a
  · intro a ha
    rw [hd, hdc]
    exact geometry_rim hT (bridge_slot_left hj' hper ha)
  · intro a
    simp only [he]
    exact bridge_turn_right (s := fun b => sideOrigin M (T.dart b)) hj' hT.turn a
  · intro a ha
    rw [he, hec]
    exact geometry_rim hT (bridge_slot_right hj' hper ha)
  · intro hz
    rw [hdp hz]
    exact origin_mem_cell T _
  · intro hz
    rw [hep hz]
    exact origin_mem_cell T _

#print axioms bridge_inheritance
end CriticalFK.P1284
