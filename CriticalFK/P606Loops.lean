import CriticalFK.P606Coupling
import CriticalFK.P606Handin
import CriticalFK.S43StatementsLocal

/-! `S49.E1_loops` (Q19b): the loops near 0 in a large disk against those of the whole plane, from the local coupling
of the two laws (`S43.WholePlaneLocalCoupling`, proved in P801). -/
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace CriticalFK.P606

theorem E1_loops_of (h : S43.WholePlane) (hL : S43.WholePlaneLocalCoupling) : S49.E1_loops := by
  refine local_coupling_reduction_of h fun ν hν r ε hr hε => ?_
  obtain ⟨R₀, h0, hR⟩ := hL ν hν r ε hr hε
  refine ⟨R₀, h0, fun R hRR νR hνR => ?_⟩
  obtain ⟨P, h1, h2, h3⟩ := hR R hRR νR hνR
  exact ⟨P, Subtype.ext h1, Subtype.ext h2, h3⟩

end CriticalFK.P606
#print axioms CriticalFK.P606.E1_loops_of
