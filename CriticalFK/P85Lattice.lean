import CriticalFK.P85Concentration
import CriticalFK.P71Disks

/-! Exact finite lattice sum for the constrained pair of disks. -/
noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal Classical
namespace CriticalFK.P85
open CriticalFK.S03

/-- Unnormalized constrained expectation of a function of the first volume. -/
def core (n k l : ℕ) (G : ℕ → ℝ) : ℝ :=
  (n:ℝ) * ∫ D, (if D ∈ volumeConstraint n k l then G (diskVolume D.1) else 0)
    ∂independentDisks k l

theorem criticalDisk_volume (p : ℕ) (j : ℤ) :
    (criticalDisk p).real {D | (diskVolume D : ℤ) = j} = volumeMass p j := by
  rw [volumeMass, volumeLaw, Measure.map_apply (measurable_of_countable _)
    (measurableSet_singleton j)]
  rfl

theorem slice (n k l j : ℕ) :
    (independentDisks k l).real {D | D ∈ volumeConstraint n k l ∧ diskVolume D.1 = j} =
      volumeMass k j * volumeMass l (remainingVolume n k l - j) := by
  have e : {D : Disk k × Disk l | D ∈ volumeConstraint n k l ∧ diskVolume D.1 = j} =
      {D | (diskVolume D : ℤ) = j} ×ˢ {D | (diskVolume D : ℤ) = remainingVolume n k l - j} := by
    ext D
    simp only [volumeConstraint, mem_ofPred_eq, mem_prod]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> omega
    · rintro ⟨h1, h2⟩; constructor <;> omega
  rw [e, independentDisks, measureReal_prod_prod, criticalDisk_volume, criticalDisk_volume]

theorem core_sum (n k l : ℕ) (G : ℕ → ℝ) :
    core n k l G = ∑ j ∈ Finset.range (2*(n+1)),
      (n:ℝ) * (volumeMass k j * volumeMass l (remainingVolume n k l - j) * G j) := by
  have e : ∀ D : Disk k × Disk l,
      (if D ∈ volumeConstraint n k l then G (diskVolume D.1) else 0) =
      ∑ j ∈ Finset.range (2*(n+1)),
        {D | D ∈ volumeConstraint n k l ∧ diskVolume D.1 = j}.indicator (fun _ => G j) D := by
    intro D
    by_cases h : D ∈ volumeConstraint n k l
    · have hr : diskVolume D.1 ∈ Finset.range (2*(n+1)) := by
        have h' : (diskVolume D.1 : ℤ) + diskVolume D.2 = 2*(n:ℤ)-k-l := h
        rw [Finset.mem_range]; omega
      rw [ite_eq_left h, Finset.sum_eq_single_of_mem _ hr]
      · rw [indicator_of_mem (show D ∈ {D' : Disk k × Disk l | D' ∈ volumeConstraint n k l ∧
          diskVolume D'.1 = diskVolume D.1} from ⟨h, rfl⟩)]
      · intro j _ hj
        exact indicator_of_notMem (fun hc => hj hc.2.symm) _
    · rw [ite_eq_right h, Finset.sum_eq_zero]
      intro j _
      exact indicator_of_notMem (fun hc => h hc.1) _
  have hm : ∀ s : Set (Disk k × Disk l), MeasurableSet s := fun s => s.to_countable.measurableSet
  unfold core
  simp_rw [e]
  rw [integral_finsetSum _ fun j _ => (integrable_const (G j)).indicator (hm _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_indicator_const _ (hm _), slice, smul_eq_mul]

theorem sum_parity (g : ℕ → ℝ) (k : ℕ) (hg : ∀ j, j % 2 ≠ k % 2 → g j = 0) (N : ℕ) :
    ∑ j ∈ Finset.range (2*N), g j = ∑ i ∈ Finset.range N, g (2*i+k%2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = 2*N+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h]
    · rw [hg (2*N+1) (by omega)]; ring
    · rw [hg (2*N) (by omega)]; ring

/-- Only the parity class of the first perimeter contributes. -/
theorem core_parity (n k l : ℕ) (G : ℕ → ℝ) :
    core n k l G = ∑ i ∈ Finset.range (n+1), (n:ℝ) * (volumeMass k (2*i+k%2 : ℕ) *
      volumeMass l (remainingVolume n k l - (2*i+k%2 : ℕ)) * G (2*i+k%2)) := by
  rw [core_sum]
  refine sum_parity (fun j => (n:ℝ) * (volumeMass k j *
    volumeMass l (remainingVolume n k l - j) * G j)) k (fun j hj => ?_) (n+1)
  have : volumeMass k j = 0 := P71.volume_parity_of k j (Or.inr (by omega))
  simp [this]
end CriticalFK.P85
