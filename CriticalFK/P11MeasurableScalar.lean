import CriticalFK.ST2Sobolev
import MoT.S03S2B
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import CriticalFK.P10Regular

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P11
open ST2

instance hOne_complete : CompleteSpace HOne :=
  (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe

instance hMinusOne_secondCountable : SecondCountableTopology HMinusOne :=
  (InnerProductSpace.toDual ℝ HOne).symm.toHomeomorph.secondCountableTopology

instance hMinusOne_polish : PolishSpace HMinusOne :=
  (InnerProductSpace.toDual ℝ HOne).symm.toHomeomorph.isClosedEmbedding.polishSpace

theorem measurable_epsilon_inverse {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Inhabited X] [MeasurableSpace Y]
    [MeasurableSpace.CountablySeparated Y] (f : X → Y)
    (hm : Measurable f) (hi : Function.Injective f) :
    Measurable (fun y => Classical.epsilon (fun x => f x = y)) := by
  let he := hm.measurableEmbedding hi
  have hfun : (fun y => Classical.epsilon (fun x => f x = y)) =
      fun y => if y ∈ range f then he.invFun y else Classical.epsilon (fun _ : X => False) := by
    funext y
    split_ifs with hy
    · obtain ⟨x, rfl⟩ := hy
      rw [he.leftInverse_invFun x]
      apply hi
      exact Classical.epsilon_spec (p := fun x' => f x' = f x) ⟨x, rfl⟩
    · have hp : (fun x => f x = y) = (fun _ : X => False) := by
        funext x
        apply propext
        exact iff_false_intro (fun hx => hy ⟨x, hx⟩)
      rw [hp]
  rw [hfun]
  exact Measurable.ite he.measurableSet_range he.measurable_invFun measurable_const

theorem measurable_localField (q : ℝ) : Measurable (localField q) :=
  MoT.S03S2.meas_add measurable_scalarPlane measurable_const

theorem localField_injective (q : ℝ) : Function.Injective (localField q) := by
  intro H K h
  exact scalarPlane_injective (add_right_cancel h)

theorem measurable_scalarize (q : ℝ) : Measurable (scalarize q) :=
  measurable_epsilon_inverse (localField q) (measurable_localField q) (localField_injective q)

theorem localField_shift (q : ℝ) (H : HMinusOne) (c : ℝ) :
    ∃ K : HMinusOne, localField q K = shift (localField q H) c := by
  obtain ⟨R, hR⟩ := P10.regular_scalar (fun _ : ℂ => c) continuous_const
    ⟨|c|, fun _ => le_rfl⟩
  refine ⟨H + R, ?_⟩
  unfold localField shift
  rw [P10.scalarPlane_add, hR]
  abel

end CriticalFK.P11
