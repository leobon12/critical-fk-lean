import CriticalFK.P165Corner
import CriticalFK.P165Tree
import CriticalFK.S08StatementsAdapters
import CriticalFK.S08StatementsRoutes

/-! `S08.U5_11_route_adapters`: measurability of all route kernels. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

lemma countable_starts : Countable SideLengths := by
  refine Function.Injective.countable (f := fun b : SideLengths => (b.left, b.right)) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h; simp_all

lemma countable_occurrence : Countable Occurrence := by
  have := side_countable
  refine Function.Injective.countable (f := fun b : Occurrence => (b.side, b.height)) ?_
  rintro ⟨_, _⟩ ⟨_, _⟩ h; simp_all

/-- Clause 6 alone; it does not use the induction for the finite trees. -/
theorem measurable_realTree (h : S07.L5_1) (k fuel : ℕ) :
    Measurable fun x : (ℝ × ℝ) × (Fin k → RealRequest) => realTargetTreeLaw fuel x.1 x.2 :=
  (tree_measurable (measurable_cornerLaw h) (cornerLaw_mass h) fuel).1

/-- Used: `S07.L5_1` (prefix laws and mass one), and only the LAST clause of
`S08.U5_11_finite_induction` (the tree law is the same-field law for valid data). -/
theorem U5_11_route_adapters_of (h1 : S07.L5_1) (h2 : S08.U5_11_finite_induction) :
    S08.U5_11_route_adapters := by
  refine ⟨.of_discrete, fun k => ?_, fun a u => ?_, fun a u => ?_, redirect_values,
    measurable_realTree h1, measurableSet_valid, fun k => ?_⟩
  · have := countable_starts
    have := countable_occurrence
    exact measurable_of_countable _
  · exact (measurable_swallow a).comp (measurable_id.prodMk measurable_const)
  · exact (measurable_redirectCorner a).comp (measurable_id.prodMk measurable_const)
  · have he : (fun x : {x : (ℝ × ℝ) × (Fin k → RealRequest) |
        x.1 ∈ F04.positiveQuadrant ∧ ValidRequests x.1 x.2} => sameFieldFamilyLaw x.1.1 x.1.2) =
        fun x => realTargetTreeLaw (k + 1) x.1.1 x.1.2 :=
      funext fun x => (h2.2.2.2.2 k x.1.1 x.2.1 x.1.2 x.2.2).symm
    rw [he]
    exact (measurable_realTree h1 k (k + 1)).comp measurable_subtype_coe

#print axioms U5_11_route_adapters_of

end CriticalFK.P165
