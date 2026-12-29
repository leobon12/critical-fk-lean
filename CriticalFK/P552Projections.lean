import CriticalFK.I01StatementsProjections

/-! Exact semantic and row-enumeration consequences for the actual chart. -/
namespace CriticalFK.P552

theorem D7_10_of : I01.D7_10 := I01.D7_10_of

theorem E7_1_semantic_of : I01.E7_1_semantic := I01.E7_1_semantic_of

theorem E7_1_matrix_of : I01.E7_1_matrix := I01.E7_1_matrix_of

theorem P7_9_of (h : I01.P7_9_readouts) (h' : I01.U7_9a) : I01.P7_9 :=
  I01.P7_9_of h h'

#print axioms P7_9_of
#print axioms D7_10_of
#print axioms E7_1_semantic_of
#print axioms E7_1_matrix_of

end CriticalFK.P552
