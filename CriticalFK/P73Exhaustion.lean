import CriticalFK.P73Decomposition
import CriticalFK.S03Witnesses

noncomputable section
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P73
open S03

def rawDiskStep (x : ℝ) (b : ℕ → ℝ≥0∞) (p : ℕ) : ℝ≥0∞ :=
  if p = 0 then 1 else
    (∑ i ∈ Finset.range (p-1), b i * b (p-2-i)) +
    ∑' j : ℕ, (2 * ∑' l : ℕ,
      (Nat.choose (j+l) l : ℝ≥0∞) * ENNReal.ofReal x ^ (j+1+l) * b l) * b (p+j-1)

def datumWeight (x : ℝ) (w : (p : ℕ) → Disk p → ℝ≥0∞) {p : ℕ} :
    PeelingData p → ℝ≥0∞
  | .inl q => w _ q.2.1 * w _ q.2.2
  | .inr q => 2 * ENNReal.ofReal x ^ (q.1+1+q.2.1.1) *
      w _ q.2.1.2.2 * w _ q.2.2

theorem datumWeight_sum (x : ℝ) (w : (p : ℕ) → Disk p → ℝ≥0∞)
    (p : ℕ) (hp : 0 < p) :
    (∑' q : PeelingData p, datumWeight x w q) =
      rawDiskStep x (fun i => ∑' D : Disk i, w i D) p := by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp only [datumWeight, rawDiskStep, Nat.ne_of_gt hp, ↓reduceIte]
  congr 1
  · rw [ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    rw [tsum_fintype]
    exact Fin.sum_univ_eq_sum_range
      (fun i => (∑' D : Disk i, w i D) * (∑' D : Disk (p-2-i), w _ D)) (p-1)
  · rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro j
    rw [ENNReal.tsum_prod']
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_sigma']
    simp_rw [ENNReal.tsum_prod', ENNReal.tsum_mul_left, tsum_fintype,
      sum_baseRing_constant _ _ (Nat.zero_lt_succ j)]
    congr 1
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro l
    rw [show j+1+l-1 = j+l by omega]
    ring

theorem rawDiskStep_mono (x : ℝ) {a b : ℕ → ℝ≥0∞} (h : a ≤ b) :
    rawDiskStep x a ≤ rawDiskStep x b := by
  intro p
  by_cases hp : p = 0
  · simp [rawDiskStep, hp]
  simp only [rawDiskStep, hp, ↓reduceIte]
  gcongr
  · exact h _
  · exact h _
  · exact h _
  · exact h _

def cutoffWeight (n : ℕ) (x : ℝ) {p : ℕ} (D : Disk p) : ℝ≥0∞ :=
  if diskEdges D < n then diskWeight x D else 0

def cutoffPartition (n : ℕ) (p : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∑' D : Disk p, cutoffWeight n x D

theorem DiskDecomposition.cutoff_step (d : DiskDecomposition) (n p : ℕ)
    (hp : 0 < p) (x : ℝ) :
    cutoffPartition (n+1) p x ≤ rawDiskStep x (fun i => cutoffPartition n i x) p := by
  change cutoffPartition (n+1) p x ≤
    rawDiskStep x (fun i => ∑' D : Disk i, cutoffWeight n x D) p
  rw [← datumWeight_sum x (fun _ => cutoffWeight n x) p hp]
  change (∑' D : Disk p, cutoffWeight (n+1) x D) ≤ _
  rw [← (d.equiv p hp).tsum_eq (datumWeight x (fun _ => cutoffWeight n x))]
  apply ENNReal.tsum_le_tsum
  intro D
  by_cases hn : diskEdges D < n+1
  · rw [cutoffWeight, if_pos hn, d.weight p hp D x]
    have hv := d.volume p hp D
    generalize he : d.equiv p hp D = q at hv ⊢
    cases q with
    | inl q =>
      obtain ⟨hA, hB⟩ := bridge_children_smaller D q hv
      simp only [datumWeight, peelingDataWeight, Sum.elim_inl, bridgeDataWeight,
        cutoffWeight, if_pos (show diskEdges q.2.1 < n by omega),
        if_pos (show diskEdges q.2.2 < n by omega), le_refl]
    | inr q =>
      obtain ⟨hA, hB⟩ := face_children_smaller hp D q hv
      simp only [datumWeight, peelingDataWeight, Sum.elim_inr, faceDataWeight,
        filledRingWeight, cutoffWeight,
        if_pos (show diskEdges q.2.1.2.2 < n by omega),
        if_pos (show diskEdges q.2.2 < n by omega), le_refl]
  · simp [cutoffWeight, hn]

theorem DiskDecomposition.cutoff_le_prefixed (d : DiskDecomposition)
    (x : ℝ) (b : ℕ → ℝ≥0∞) (hb : rawDiskStep x b ≤ b) (n : ℕ) :
    ∀ p, cutoffPartition n p x ≤ b p := by
  induction n with
  | zero => intro p; simp [cutoffPartition, cutoffWeight]
  | succ n ih =>
    intro p
    by_cases hp : p = 0
    · subst p
      have h0 : 1 ≤ b 0 := by simpa [rawDiskStep] using hb 0
      convert h0 using 1
      simp [cutoffPartition, cutoffWeight, (show (default : Disk 0) = pointDisk from rfl),
        diskEdges, diskWeight, diskLoops, diskVolume, pointDisk]
    · exact (d.cutoff_step n p (Nat.pos_of_ne_zero hp) x).trans
        ((rawDiskStep_mono x ih p).trans (hb p))

theorem diskPartition_eq_iSup_cutoff (p : ℕ) (x : ℝ) :
    diskPartition p x = ⨆ n, cutoffPartition n p x := by
  apply le_antisymm
  · rw [diskPartition, ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro s
    let n := s.sup diskEdges + 1
    apply le_iSup_of_le n
    exact (ENNReal.sum_le_tsum s).trans' (Finset.sum_le_sum fun D hD => by
      have hD' : diskEdges D < n :=
        Nat.lt_succ_of_le (Finset.le_sup (f := diskEdges) hD)
      simp only [cutoffWeight, if_pos hD', le_refl])
  · apply iSup_le
    intro n
    apply ENNReal.tsum_le_tsum
    intro D
    simp only [cutoffWeight]
    split_ifs <;> simp

/-- Finite-map exhaustion selects the least solution; no convergence is assumed. -/
theorem DiskDecomposition.partition_le_prefixed (d : DiskDecomposition)
    (x : ℝ) (b : ℕ → ℝ≥0∞) (hb : rawDiskStep x b ≤ b) (p : ℕ) :
    diskPartition p x ≤ b p := by
  rw [diskPartition_eq_iSup_cutoff]
  exact iSup_le fun n => d.cutoff_le_prefixed x b hb n p

#print axioms DiskDecomposition.partition_le_prefixed
end CriticalFK.P73
