import CriticalFK.P204Kernels
import CriticalFK.P206Coding
import Mathlib.Probability.Kernel.CondDistrib

/-! Disintegration and counting in U6.1b. These steps use only the probability
and field-marginal clauses of a preliminary coupling. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P203
open CriticalFK.S10

theorem measurable_selectedWall (n : ℕ) :
    Measurable (fun S : WallSystem => selectedWall S n) :=
  (P204.measurable_option_getD _).comp (measurable_pi_apply n)

theorem measurableSet_wallSlot (n : ℕ) :
    MeasurableSet {S : WallSystem | (S n).isSome} :=
  P204.measurableSet_isSome.preimage (measurable_pi_apply n)

theorem preliminary_wallKernel {p : Bool}
    (h : PreliminaryCoupling p (preliminaryLaw p)) :
    IsWallKernel p (wallKernel p) := by
  let := P206.wall_standardBorel
  let : Nonempty S10.Wall := ⟨defaultWall⟩
  let : IsProbabilityMeasure (preliminaryLaw p) := h.1
  let K := condDistrib (Prod.snd : WallSample → WallSystem) Prod.fst (preliminaryLaw p)
  apply Classical.epsilon_spec
  refine ⟨K, inferInstance, ?_⟩
  rw [← h.2.1]
  change ((preliminaryLaw p).map Prod.fst).compProd
    (condDistrib Prod.snd Prod.fst (preliminaryLaw p)) = _
  rw [compProd_map_condDistrib measurable_fst.aemeasurable measurable_snd.aemeasurable]
  exact Measure.map_id

theorem preliminary_loopIntensity {p : Bool}
    (h : PreliminaryCoupling p (preliminaryLaw p)) :
    IsLoopIntensity p (loopIntensity p) := by
  have hK := preliminary_wallKernel h
  let : IsMarkovKernel (wallKernel p) := hK.1
  let K : Kernel AuxiliaryField S10.Wall := Kernel.sum (fun n =>
    ((wallKernel p).restrict (measurableSet_wallSlot n)).map (fun S => selectedWall S n))
  apply Classical.epsilon_spec
  refine ⟨K, inferInstance, ?_⟩
  have he : auxiliaryLaw.compProd (wallKernel p) = (preliminaryLaw p).map id := by
    rw [Measure.map_id]
    exact hK.2
  change auxiliaryLaw.compProd
    (Kernel.sum (fun n => ((wallKernel p).restrict (measurableSet_wallSlot n)).map
      (fun S => selectedWall S n))) = _
  rw [P204.counted_readout _ _ _ id measurable_id he
    _ measurableSet_wallSlot _ measurable_selectedWall]
  rw [wallCampbell,
    Measure.map_sum (measurable_fst.fst.prodMk measurable_snd).aemeasurable]
  congr 1
  funext n
  have hm : Measurable (fun x : WallSample => (x, selectedWall x.2 n)) :=
    measurable_id.prodMk ((measurable_selectedWall n).comp measurable_snd)
  rw [Measure.map_map (measurable_fst.fst.prodMk measurable_snd) hm]
  rfl

/-- No additional selection or sigma-finiteness premise is required for
the two conditional kernels once the preliminary coupling is constructed. -/
theorem preliminary_kernels {p : Bool}
    (h : PreliminaryCoupling p (preliminaryLaw p)) :
    IsWallKernel p (wallKernel p) ∧ IsMarkovKernel (wallKernel p) ∧
      IsLoopIntensity p (loopIntensity p) ∧ IsSFiniteKernel (loopIntensity p) := by
  have hw := preliminary_wallKernel h
  have hl := preliminary_loopIntensity h
  exact ⟨hw, hw.1, hl, hl.1⟩

end CriticalFK.P203
