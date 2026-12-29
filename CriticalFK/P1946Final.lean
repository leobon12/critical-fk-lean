import CriticalFK.P1946

noncomputable section
namespace CriticalFK.P1946
open P1854

/-- The tour is the pair of fans, with the clause `begins` of `RayFacts`. -/
theorem Gap7_of : CriticalFK.P1854.Gap7 := Gap7_from fun _ _ _ hN A j h => (hN.ray A j h).begins

end CriticalFK.P1946
#print axioms CriticalFK.P1946.Gap7_of
