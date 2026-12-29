import CriticalFK.P505Readout
import CriticalFK.P659Law
import CriticalFK.P84Ring
import CriticalFK.P70
import CriticalFK.P73Proofs

noncomputable section
open Set MeasureTheory
namespace CriticalFK.P505
open I01

/-- The exact ring cut, from the finished counting theorems of Section 3. -/
theorem ring_law : S03.U3_ring :=
  P84.U3_ring_of P70.U3_tutte_of P73.U3_gasketWeights_of P73.E3_3_of

theorem FiniteFanRealization_of : CriticalFK.I01.FiniteFanRealization := by
  intro P hP
  refine ⟨palmWeight_measurable P, P659.pairLaw_probability ring_law hP, ?_⟩
  filter_upwards [pairLaw_cut ring_law P] with z hz
  refine ⟨hz, finitePrimary_measurable P (pairAreaUnit P), finitePrimary_prefix z P _, ?_⟩
  intro a c hc
  exact ⟨finiteCaller_injective z a hc, fun e he => (callerTrace_injective z.2.1 c he).1⟩

end CriticalFK.P505

#print axioms CriticalFK.P505.FiniteFanRealization_of
