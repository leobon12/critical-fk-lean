import CriticalFK.ST4Tests
import CriticalFK.A01Metric

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.ST4.Tests

/-- A01's independent round metric witnesses the actual completion predicate,
not the DG predicate or the critical sphere law. -/
theorem completion_predicate_nonempty :
    ∃ d : ST2.SphereDistance, ST2.CompletionAddsMarks d :=
  ⟨A01.roundDistance, A01.round_completion⟩

/-- An explicit continuous loop with nontrivial trace. -/
def excursionLoop : ST3.ParametrizedLoop :=
  ⟨fun t => OnePoint.some ((dist t (0 : ST3.LoopCircle) : ℝ) : ℂ),
    OnePoint.continuous_coe.comp
      (Complex.continuous_ofReal.comp (continuous_id.dist continuous_const))⟩

theorem excursion_nonconstant : 0 < (ST3.loopOf excursionLoop).diameter := by
  rw [ST3.Loop.diameter, ST3.trace_loopOf]
  let b : ST3.LoopCircle := ((1 / 2 : ℝ) : ST3.LoopCircle)
  have hb : b ≠ 0 := by
    change ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0
    intro h
    have hz := (AddCircle.coe_eq_zero_iff_of_mem_Ico
      (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num)).mp h
    norm_num at hz
  apply Metric.diam_pos
  · refine ⟨excursionLoop b, ⟨b, rfl⟩, excursionLoop 0, ⟨0, rfl⟩, ?_⟩
    intro he
    have he' := OnePoint.coe_injective he
    change ((dist b (0 : ST3.LoopCircle) : ℝ) : ℂ) =
      ((dist (0 : ST3.LoopCircle) 0 : ℝ) : ℂ) at he'
    have hd := Complex.ofReal_injective he'
    exact hb (dist_eq_zero.mp (by simpa using hd))
  · exact (isCompact_range excursionLoop.continuous).isBounded

def exampleLoop : ST3.NonconstantLoop := ⟨ST3.loopOf excursionLoop, excursion_nonconstant⟩

theorem nonconstant_loops_nonempty : Nonempty ST3.NonconstantLoop := ⟨exampleLoop⟩

theorem two_actual_occurrences :
    (ST3.finiteCollection {exampleLoop, exampleLoop}).multiplicity exampleLoop = 2 := by
  simp [ST3.finiteCollection]

#print axioms completion_predicate_nonempty
#print axioms nonconstant_loops_nonempty
#print axioms two_actual_occurrences

end CriticalFK.ST4.Tests
