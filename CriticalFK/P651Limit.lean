import CriticalFK.S48DefsFan
import CriticalFK.P149BoundaryLaw
import CriticalFK.P468Marks

/-! P651: critical boundary-length shifts preserve the disk with its independent loops. -/

noncomputable section
open MeasureTheory
open scoped Classical

namespace CriticalFK.P651

/-- The rerooting readout is measurable even away from the good boundary states. -/
theorem measurable_turn (u : ℝ) : Measurable (S48.turn u) := by
  have hm : Measurable (fun d : S04.RootedState =>
      (d.1, S04.boundaryLabel d.1.2.2 d.2 u)) :=
    measurable_fst.prodMk (P91.measurable_mark u).snd
  exact hm.prodMap measurable_id

/-- The length-sampled root may be shifted by any real fraction of the circumference. -/
theorem turn_law (u : ℝ) : S48.unitLaw.map (S48.turn u) = S48.unitLaw := by
  have H := P149.critical_boundary_good (s := 1) zero_lt_one
  let : IsProbabilityMeasure (S04.diskLaw 2 1) :=
    ((P149.disk_joint 1 zero_lt_one).1 2 (Or.inr rfl)).2
  let : IsProbabilityMeasure (S05.K 2 1) := P91.sampled_prob zero_lt_one H
  let f : S04.RootedState → S04.RootedState :=
    fun d => (d.1, S04.boundaryLabel d.1.2.2 d.2 u)
  have hf : Measurable f := measurable_fst.prodMk (P91.measurable_mark u).snd
  change ((S05.K 2 1).prod
    (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)).map (Prod.map f id) = _
  rw [← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  exact congrArg (fun μ : Measure S04.RootedState =>
    μ.prod (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection))
    (P468.sampled_shift zero_lt_one H u)

end CriticalFK.P651
