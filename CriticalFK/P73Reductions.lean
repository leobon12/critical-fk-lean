import CriticalFK.P73RingCount
import CriticalFK.P73RealRecursion

/-! Exact reductions of the two P73 obligations. Their finiteness and
root-deletion inputs are discharged in `P73Proofs`. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P73
open S03

/-- The nondefinitional analytic part of `U3_gasketWeights` is finiteness. -/
theorem gasketWeights_iff_finite : S03.U3_gasketWeights ↔
    ∀ j : ℕ, 0 < j → ∀ x : ℝ, 0 ≤ x → x ≤ X → gasketWeight j x ≠ ⊤ := by
  constructor
  · intro h j hj x hx hX
    exact (h.2 j hj x hx hX).1
  · intro h
    refine ⟨ring_first_base_card, ?_⟩
    intro j hj x hx hX
    exact ⟨h j hj x hx hX, gasket_real_formula hj hx (h j hj x hx hX)⟩

/-- Under precisely the allowed predecessors, the extended recursion is the
only remaining clause of `E3_3`. -/
theorem E3_3_iff_extended (hg : S03.U3_gasketWeights) (hd : S03.U3_disk) :
    S03.E3_3 ↔ ∀ p : ℕ, 1 ≤ p → ∀ x : ℝ, 0 ≤ x →
      diskPartition p x =
        (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
        ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    intro p hp x hx hX
    exact real_recursion_of_extended hg hd hx hX (h p hp x hx)

#print axioms gasketWeights_iff_finite
#print axioms E3_3_iff_extended
end CriticalFK.P73
