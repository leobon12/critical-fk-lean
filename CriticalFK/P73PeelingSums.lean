import CriticalFK.P73RingCount

/-! Extended-valued sums of the ordered bridge and outer-base ring data.
These are the combinatorial parameter spaces; identifying them with the actual
root deletion on `S03.Disk` is a separate geometric assertion. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P73
open S03

lemma diskPartition_eq_sum (p : ℕ) (x : ℝ) :
    diskPartition p x = ∑' D : Disk p, diskWeight x D := rfl

abbrev BaseRing (j l : ℕ) :=
  {w : RingWord j l // ∀ i : Fin (j+l), i.val = 0 → w.val i = true}

abbrev FilledRing (j : ℕ) := Σ l : ℕ, BaseRing j l × Disk l

def filledRingWeight {j : ℕ} (x : ℝ) (q : FilledRing j) : ℝ≥0∞ :=
  2 * ENNReal.ofReal x ^ (j + q.1) * diskWeight x q.2.2

lemma sum_baseRing_constant (j l : ℕ) (hj : 0 < j) (a : ℝ≥0∞) :
    (∑ _w : BaseRing j l, a) = (Nat.choose (j+l-1) l : ℝ≥0∞) * a := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ring_first_base_card j l hj]

/-- The disk color is prescribed, so the only factor two is the ring loop. -/
theorem filledRing_partition (j : ℕ) (hj : 0 < j) (x : ℝ) :
    (∑' q : FilledRing j, filledRingWeight x q) = gasketWeight j x := by
  rw [ENNReal.tsum_sigma']
  simp only [filledRingWeight]
  simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ← diskPartition_eq_sum,
    tsum_fintype, sum_baseRing_constant j _ hj]
  simp only [gasketWeight, Nat.ne_of_gt hj, ↓reduceIte]
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro l
  ring

abbrev BridgeData (p : ℕ) := Σ i : Fin (p-1), Disk i.val × Disk (p-2-i.val)
abbrev FaceData (p : ℕ) := Σ j : ℕ, FilledRing (j+1) × Disk (p+j-1)
abbrev PeelingData (p : ℕ) := BridgeData p ⊕ FaceData p

def bridgeDataWeight {p : ℕ} (x : ℝ) (q : BridgeData p) : ℝ≥0∞ :=
  diskWeight x q.2.1 * diskWeight x q.2.2

def faceDataWeight {p : ℕ} (x : ℝ) (q : FaceData p) : ℝ≥0∞ :=
  filledRingWeight x q.2.1 * diskWeight x q.2.2

def peelingDataWeight {p : ℕ} (x : ℝ) : PeelingData p → ℝ≥0∞ :=
  Sum.elim (bridgeDataWeight x) (faceDataWeight x)

theorem bridgeData_partition (p : ℕ) (x : ℝ) :
    (∑' q : BridgeData p, bridgeDataWeight x q) =
      ∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x := by
  rw [ENNReal.tsum_sigma']
  simp only [bridgeDataWeight]
  simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ← diskPartition_eq_sum]
  rw [tsum_fintype]
  exact Fin.sum_univ_eq_sum_range (fun i => diskPartition i x * diskPartition (p-2-i) x) (p-1)

theorem faceData_partition (p : ℕ) (x : ℝ) :
    (∑' q : FaceData p, faceDataWeight x q) =
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x := by
  rw [ENNReal.tsum_sigma']
  simp only [faceDataWeight]
  simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
    ← diskPartition_eq_sum, filledRing_partition _ (Nat.zero_lt_succ _)]

/-- Tonelli factorization is valid at every fugacity, including divergent sums. -/
theorem peelingData_partition (p : ℕ) (x : ℝ) :
    (∑' q : PeelingData p, peelingDataWeight x q) =
      (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  exact congrArg₂ (· + ·) (bridgeData_partition p x) (faceData_partition p x)

/-- A weight-preserving equivalence is the precise remaining combinatorial input.
This lemma does not assert that such an equivalence has been constructed. -/
theorem disk_recursion_of_equiv {p : ℕ} (e : Disk p ≃ PeelingData p) (x : ℝ)
    (hw : ∀ D, diskWeight x D = peelingDataWeight x (e D)) :
    diskPartition p x =
      (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x := by
  calc
    diskPartition p x = ∑' D : Disk p, peelingDataWeight x (e D) := tsum_congr hw
    _ = ∑' q : PeelingData p, peelingDataWeight x q := e.tsum_eq _
    _ = _ := peelingData_partition p x

#print axioms filledRing_partition
#print axioms peelingData_partition
#print axioms disk_recursion_of_equiv
end CriticalFK.P73
