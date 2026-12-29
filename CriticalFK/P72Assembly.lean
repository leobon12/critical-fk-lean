import CriticalFK.P72Coefficients
import CriticalFK.P73RealRecursion

/-! Results of P72. `U3_core_of` is complete. E3.2 is proved from Tutte's
correspondence and the finiteness of the critical disk sum; `E3_2_of_gasketWeights`
takes that finiteness from U3.gasketWeights, which is not in the "from" list of
E3.2 (it does not need E3.2). -/
namespace CriticalFK.P72

theorem E3_2_of_gasketWeights (ht : CriticalFK.S03.U3_tutte) (hd : CriticalFK.S03.U3_disk)
    (hg : CriticalFK.S03.U3_gasketWeights) : CriticalFK.S03.E3_2 :=
  E3_2_of_finite ht (P73.diskPartition_ne_top_of_gasket hg hd 2 S03.X X_pos.le le_rfl)

/-- Given Tutte's correspondence, E3.2 is equivalent to the critical finiteness. -/
theorem E3_2_iff_finite (ht : CriticalFK.S03.U3_tutte) :
    CriticalFK.S03.E3_2 ↔ S03.diskPartition 2 S03.X ≠ ⊤ :=
  ⟨finite_of_E3_2, E3_2_of_finite ht⟩

#check (U3_core_of : CriticalFK.S03.E3_2 → CriticalFK.S03.U3_core)
#print axioms U3_core_of
#print axioms exists_bijection
#print axioms coefficient_zero
#print axioms coefficient_even
#print axioms coefficient_odd
#print axioms E3_2_of_finite
#print axioms E3_2_of_gasketWeights
#print axioms E3_2_iff_finite
end CriticalFK.P72
