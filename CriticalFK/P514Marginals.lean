import CriticalFK.I01StatementsOrdinary
import CriticalFK.P191MarkedBundle
import CriticalFK.P372Measurable
import CriticalFK.P502Reader

/-! P514. E9.1: the raw winding and traversal costs of an ordinary extraction at
scale j and offset i have the prototype law of index (index j - i). The costs count
edges, so the unit of the extraction does not enter. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P514
open I01

theorem palmPassage_reader : S17.MeasurableReader palmPassage := by
  have h : ∀ k, S17.MeasurableReader (passage (fun _ => k)
      (fun _ (z : FiniteSample k × ST1.Flag (ST4.size k)) => z.1) prototypeChart
      (fun _ => 1)) :=
    fun k => P502.measurableReader _ _ (fun _ => measurable_fst) _ _
  refine ⟨fun _ => (h 0).1 0, fun j w => ?_, fun j w => measurable_const,
    fun j w t => ?_, fun j w a => ?_⟩
  · apply measurableSet_setOfPred.mpr
    apply P191.measurable_sigma_out
    exact fun k => measurableSet_setOfPred.mp ((h k).2.1 j w)
  · apply P191.measurable_sigma_out
    exact fun k => (h k).2.2.2.1 j w t
  · apply P191.measurable_sigma_out
    exact fun k => (h k).2.2.2.2 j w a

theorem palmCosts_measurable : Measurable (fun z : PalmSample =>
    (S17.windingCost palmPassage z 0 shellGeometry prototypeShell,
     S17.traversalCost palmPassage z 0 shellGeometry prototypeShell)) :=
  (P372.measurable_windingCost palmPassage_reader 0 _ _).prodMk
    (P372.measurable_traversalCost palmPassage_reader 0 _ _)

theorem OrdinaryCostMarginals_of : I01.OrdinaryCostMarginals := by
  intro Ω _ x hx ξ i j
  obtain ⟨-, -, -, -, -, -, -, hf, -⟩ := hx
  obtain ⟨hm, hl⟩ := hf i j
  unfold jointPrototypeLaw
  change _ = (ordinaryLaw (x.perimeter i j)).map _
  rw [← hl, Measure.map_map palmCosts_measurable hm]
  rfl

end CriticalFK.P514

#print axioms CriticalFK.P514.palmPassage_reader
#print axioms CriticalFK.P514.OrdinaryCostMarginals_of
#print axioms CriticalFK.I01.OrdinaryCostMarginals
