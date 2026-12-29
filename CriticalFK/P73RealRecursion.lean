import CriticalFK.S03StatementsCombinatorics

/-! Passing from extended partition sums to the real identities. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P73
open S03

lemma diskPartition_at_zero (p : ℕ) : diskPartition p 0 = diskCoefficient p 0 := by
  apply tsum_congr
  intro D
  by_cases h : diskVolume D = 0
  · simp [diskWeight, h]
  · simp [diskWeight, h, zero_pow h]

lemma diskPartition_at_zero_ne_top (hd : S03.U3_disk) (p : ℕ) :
    diskPartition p 0 ≠ ⊤ := by
  rw [diskPartition_at_zero]
  obtain ⟨a, ha⟩ := hd.1 p 0
  rw [ha]
  exact ENNReal.natCast_ne_top a

/-- Finiteness already present in the gasket statement implies finite disks.
The zero-fugacity endpoint uses the finite constant coefficient instead. -/
theorem diskPartition_ne_top_of_gasket (hg : S03.U3_gasketWeights)
    (hd : S03.U3_disk) (p : ℕ) (x : ℝ) (hx : 0 ≤ x) (hX : x ≤ X) :
    diskPartition p x ≠ ⊤ := by
  by_cases hx0 : x = 0
  · subst x; exact diskPartition_at_zero_ne_top hd p
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  have hg1 := (hg.2 1 (by omega) x hx hX).1
  simp only [gasketWeight, one_ne_zero, ↓reduceIte] at hg1
  have hs := ENNReal.lt_top_of_mul_ne_top_right hg1 (by norm_num)
  have ht := ENNReal.ne_top_of_tsum_ne_top hs.ne p
  have hc : Nat.choose (1+p-1) p = 1 := by simp
  simp only [hc, Nat.cast_one, one_mul] at ht
  exact (ENNReal.lt_top_of_mul_ne_top_right ht
    (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hxpos)))).ne

lemma gasket_real_formula {j : ℕ} (hj : 0 < j) {x : ℝ} (hx : 0 ≤ x)
    (hfin : gasketWeight j x ≠ ⊤) :
    g j x = 2 * ∑' l : ℕ,
      (Nat.choose (j+l-1) l : ℝ) * x^(j+l) * F l x := by
  have hj0 := Nat.ne_of_gt hj
  have hs : (∑' l : ℕ, (Nat.choose (j+l-1) l : ℝ≥0∞) *
      ENNReal.ofReal x ^ (j+l) * diskPartition l x) ≠ ⊤ := by
    exact (ENNReal.lt_top_of_mul_ne_top_right
      (by simpa only [gasketWeight, hj0, ↓reduceIte] using hfin) (by norm_num)).ne
  simp only [g, gasketWeight, hj0, ↓reduceIte, ENNReal.toReal_mul,
    ENNReal.toReal_ofNat]
  rw [ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top hs)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hx, F]

/-- Once the extended identity is proved, no additional convergence input is
needed beyond the two named predecessors of E3.3. -/
theorem real_recursion_of_extended (hg : S03.U3_gasketWeights)
    (hd : S03.U3_disk) {p : ℕ} {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ X)
    (he : diskPartition p x =
      (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x) :
    F p x = (∑ i ∈ Finset.range (p-1), F i x * F (p-2-i) x) +
      ∑' j : ℕ, g (j+1) x * F (p+j-1) x := by
  have hf (k : ℕ) := diskPartition_ne_top_of_gasket hg hd k x hx hX
  have hb : (∑ i ∈ Finset.range (p-1),
      diskPartition i x * diskPartition (p-2-i) x) ≠ ⊤ := by
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.mul_ne_top (hf i) (hf _)
  have ht (j : ℕ) : gasketWeight (j+1) x * diskPartition (p+j-1) x ≠ ⊤ :=
    ENNReal.mul_ne_top (hg.2 _ (by omega) x hx hX).1 (hf _)
  have hs : (∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x) ≠ ⊤ := by
    exact ne_top_of_le_ne_top (hf p) (he ▸ le_add_left le_rfl)
  change (diskPartition p x).toReal = _
  rw [he, ENNReal.toReal_add hb hs, ENNReal.toReal_sum
    (fun i _ => ENNReal.mul_ne_top (hf i) (hf _)), ENNReal.tsum_toReal_eq ht]
  simp only [ENNReal.toReal_mul, F, g]

#print axioms diskPartition_ne_top_of_gasket
#print axioms gasket_real_formula
#print axioms real_recursion_of_extended
end CriticalFK.P73
