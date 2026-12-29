import CriticalFK.P1076Disk
import CriticalFK.P1076Transfer

/-! Bounded geometry and finite-window transfer are proved. The remaining
exterior geometry and common-event measurability are independent tasks. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1076
open S10 P801 P1013

/-- Transfer a bounded realized tree through a punctured conformal chart.
Use P1076.ae_disk_regular (P1076Disk), P201.ex_map/ex_uniq (P201Ext) and
P201.coup_toU/coup_toD (P201TrLaw), with P201Tr's cells. Restore the pole in
its cell at every active address; reindex by components. Transfer null
carpets, sign multiplicities, compact containment and shrinking through
the chart, using its extension on the Jordan side. -/
def Gap1 : Prop := S43.U6_1a → U6_1c_disk → BoundaryComparison →
  ∀ W : S10.Wall, W.Valid → pole ∉ W.loop.trace → ∀ s : Side,
    ¬ Bornology.IsBounded (points (sideWindow W s)) →
    ∀ᵐ h ∂gffLaw (sideWindow W s) (fun _ => W.datum s), SideGeometry W s h

/-- Build one completion-measurable geometric event on wall/field pairs.
Use P202.measurable_sw and measurable_datum (P202SideWindow), then the ambient
states in P38AmbientTree and the analytic Jordan events in P38JordanEvents.
Recover spherical cells from planar windows and pole membership; express
the remaining geometry with countable tests, including the shrinking
condition. Invalid walls are guarded in sideEvent. -/
def Gap2 : Prop := S43.U6_1a → NullSideEvents

theorem boundedDisk_of_dirichlet {U : Window} (hU : IsDirichletDomain U)
    (hb : Bornology.IsBounded (points U)) : S43.BoundedDisk U := by
  rcases hU with hd | he
  · exact hd
  · have hu := hb.union (P202.bounded_compl he)
    rw [union_compl_self] at hu
    exact (NormedSpace.unbounded_univ ℝ ℂ hu).elim

theorem ae_bounded_side (hF : S43.U6_1a) (hB : BoundaryComparison)
    {W : S10.Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side)
    (hb : Bornology.IsBounded (points (sideWindow W s))) :
    ∀ᵐ h ∂gffLaw (sideWindow W s) (fun _ => W.datum s), SideGeometry W s h := by
  have hd := boundedDisk_of_dirichlet (P202.side_dirichlet hW hp s) hb
  have hr := open_eq_onSphere_of_bounded (P209.side_open hW s) hb
    (P209.points_sideWindow hW s)
  filter_upwards [ae_disk_regular hF hB hd (W.datum s)] with h ⟨D, hd, ht, hg⟩
  exact ⟨D, hd.trans hr.symm, ht, hg⟩

theorem fixedSides_of_exterior (h1 : Gap1) (hF : S43.U6_1a)
    (hD : U6_1c_disk) (hB : BoundaryComparison) : FixedSides := by
  intro W hW hp s
  by_cases hb : Bornology.IsBounded (points (sideWindow W s))
  · exact ae_bounded_side hF hB hW hp s hb
  · exact h1 hF hD hB W hW hp s hb

/-- Assembly of the exact requested implication from the two independent
remaining obligations. All measure transport is in P1076Transfer. -/
theorem Gap2_of_plan (h1 : Gap1) (h2 : Gap2) : CriticalFK.P1013.Gap2 :=
  Gap2_of_inputs (fixedSides_of_exterior h1) h2

#print axioms ae_bounded_side
#print axioms Gap2_of_plan
end CriticalFK.P1076
