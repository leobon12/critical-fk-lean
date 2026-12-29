import CriticalFK.P1041Image

/-! P1041: adding the boundary loop is measurable. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal

namespace CriticalFK.P1041
open ST3 (Loop LoopCollection Occurrence occurrenceLoop Sphere)
open P990 (K Chart DiskCode DiskFamily)
open P609 (Lc L)
open S49 (withEdge)

local instance : PolishSpace Loop := ST3.loop_polish
local instance : PolishSpace LoopCollection := ST3.collection_polish

/-- The boundary loop of the half-plane. -/
def edge : Loop := P611.exists_edge.choose

theorem withEdge_eq (Γ : LoopCollection) :
    withEdge Γ = P13.recoverCollection (Measure.dirac edge + P13.counting Γ) := by
  rw [← P13.recoverCollection_counting (withEdge Γ)]
  congr 1
  obtain ⟨b, h1, h2, h3⟩ := P611.withEdge_spec Γ
  have h4 : occurrenceLoop (b none) = edge :=
    P209.loop_eq_of_trace_eq h2 P611.exists_edge.choose_spec.1 (h3.trans P611.exists_edge.choose_spec.2.symm)
  refine Measure.ext fun E hE => ?_
  rw [P13.counting, P13.counting, Measure.add_apply, Measure.sum_apply _ hE, Measure.sum_apply _ hE,
    ← b.tsum_eq, ← (Equiv.optionEquivSumPUnit.{0} (Occurrence Γ)).symm.tsum_eq, ENNReal.summable.tsum_sum ENNReal.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl, Equiv.optionEquivSumPUnit_symm_inr, tsum_fintype,
    Finset.univ_unique, Finset.sum_singleton, h1, h4]
  exact add_comm _ _

theorem withEdge_meas : Measurable withEdge := by
  rw [funext withEdge_eq]
  exact P13.recoverCollection_measurable.comp (measurable_const.add P13.counting_measurable)

theorem Lc_meas (h : S43.U6_1a) (s : Side) (e : Bool) : Measurable (Lc s e) := by
  have h1 : Measurable fun ψ : HField => L (shift ψ (-P609.cv s e)) := (P609.L_meas h).comp (Lib.N7_4Fin.measurable_shift _)
  unfold Lc
  cases e
  · exact h1
  · exact withEdge_meas.comp h1

end CriticalFK.P1041
