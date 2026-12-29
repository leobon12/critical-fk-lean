import CriticalFK.P38FreshOuterControl
import CriticalFK.P38StoppedEstimate
import CriticalFK.P1022Plan

/-! The exact P1022 outer-radius target, by the fresh joint outer-size
bound at the first radius crossing of this branch's own exploration. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P38
open S10 P1022

theorem Gap4_of : P1022.Gap4 := by
  intro h ε η hε hη
  obtain ⟨C, hC, N, hfresh⟩ := exists_fresh_outer_control h hε hη
  refine ⟨C, hC, N, ?_⟩
  intro a ha R _ c
  have hU := P203.fieldBall_boundedDisk R
  have hz : (0 : ℂ) ∈ points (P203.fieldBall R) := by
    rw [P203.points_fieldBall]
    exact mem_ball_self (by positivity)
  have hh := crossing_probability_le h ha (measurable_outerFailure h.1 a C η N)
    (ENNReal.ofReal ε) (fun V hV hzV d hr => hfresh a ha V hV hzV hr d) hU c hz
  convert hh using 1
  congr 1
  ext k
  simp only [mem_ofPred_eq, OuterFailure, BranchOutside, ← pointState_add]
  simp only [stoppedDomain, stoppedState, stoppedAddress, pointState,
    Nat.zero_add, Nat.add_zero, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  tauto

#print axioms Gap4_of
end CriticalFK.P38
