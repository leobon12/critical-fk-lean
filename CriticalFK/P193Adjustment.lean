import CriticalFK.P193Sampling
import CriticalFK.P181Triple

/-! The sampling and exact three-mark adjustment clauses of U5.19b, page 85. -/
namespace CriticalFK.P193

theorem U5_19b_of : CriticalFK.S09.U5_19b :=
  ⟨AreaTripleSampling_of, P181.TripleAdjustment_of⟩

end CriticalFK.P193
