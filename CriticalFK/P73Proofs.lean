import CriticalFK.P73DiskDecomposition
import CriticalFK.P73GasketBound

open scoped ENNReal BigOperators
namespace CriticalFK.P73
open S03

theorem U3_gasketWeights_of : CriticalFK.S03.U3_gasketWeights :=
  diskDecomposition.gasketWeights

theorem E3_3_of : CriticalFK.S03.E3_3 := by
  refine ⟨fun p hp x _ => diskDecomposition.extended p hp x, ?_⟩
  intro p hp x hx hX
  have he := diskDecomposition.extended p hp x
  have hf (k : ℕ) := diskDecomposition.disk_finite k x hX
  have hb : (∑ i ∈ Finset.range (p-1),
      diskPartition i x * diskPartition (p-2-i) x) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (hf i) (hf _)
  have ht (j : ℕ) : gasketWeight (j+1) x * diskPartition (p+j-1) x ≠ ⊤ :=
    ENNReal.mul_ne_top (diskDecomposition.gasket_finite _ (by omega) x hX) (hf _)
  have hs : (∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x) ≠ ⊤ :=
    ne_top_of_le_ne_top (hf p) (he ▸ le_add_left le_rfl)
  change (diskPartition p x).toReal = _
  rw [he, ENNReal.toReal_add hb hs, ENNReal.toReal_sum
    (fun i _ => ENNReal.mul_ne_top (hf i) (hf _)), ENNReal.tsum_toReal_eq ht]
  simp only [ENNReal.toReal_mul, F, g]

#print axioms U3_gasketWeights_of
#print axioms E3_3_of
end CriticalFK.P73
