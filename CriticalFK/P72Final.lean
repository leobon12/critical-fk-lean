import CriticalFK.P72Assembly

/-! The two results of P72 in the form in which they are handed in. -/
namespace CriticalFK.P72

theorem E3_2_of (h1 : CriticalFK.S03.U3_tutte) (h2 : CriticalFK.S03.U3_disk)
    (h3 : CriticalFK.S03.U3_gasketWeights) : CriticalFK.S03.E3_2 :=
  E3_2_of_gasketWeights h1 h2 h3

#check (E3_2_of : CriticalFK.S03.U3_tutte → CriticalFK.S03.U3_disk →
  CriticalFK.S03.U3_gasketWeights → CriticalFK.S03.E3_2)
#check (U3_core_of : CriticalFK.S03.E3_2 → CriticalFK.S03.U3_core)
#print axioms E3_2_of
#print axioms U3_core_of
end CriticalFK.P72
