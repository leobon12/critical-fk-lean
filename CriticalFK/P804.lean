import CriticalFK.P804Outline
import CriticalFK.P804Trace

/-! P804: chosen caps and disjoint physical seed coordinates of trace children. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P804
open I01 S03 S08 S48 P657

theorem traceGeometry : TraceGeometry := by
  intro D _ u w _ J _
  have hstart : (startCaller J u w).disk = J.interior := by cases w <;> rfl
  constructor
  · intro e f hef
    apply pairwise_darts (caller_disjoint (seeded J u) (startCaller J u w))
      e.property.1 f.property.1
    intro hij
    apply hef
    apply Subtype.ext
    apply Prod.ext hij
    have hh := e.property.1
    rw [hij,f.property.1] at hh
    exact (Option.some.inj hh).symm
  · intro e
    simpa only [hstart] using caller_misses (List.mem_of_getElem? e.property.1)

theorem Gap7_of : CriticalFK.P657.Gap7 := Gap7_from traceGeometry

end CriticalFK.P804

#print axioms CriticalFK.P804.Gap7_of
