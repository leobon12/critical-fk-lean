import CriticalFK.P73Incidences
import CriticalFK.P73PeelingSums

/-! The statistics required of occurrence surgery. The concrete witness is
constructed in `P73DiskDecomposition`. -/
noncomputable section
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P73
open S03

def peelingVolume {p : ℕ} : PeelingData p → ℕ
  | .inl q => diskVolume q.2.1 + diskVolume q.2.2
  | .inr q => q.1 + 1 + q.2.1.1 + diskVolume q.2.1.2.2 + diskVolume q.2.2

def peelingLoops {p : ℕ} : PeelingData p → ℕ
  | .inl q => diskLoops q.2.1 + diskLoops q.2.2
  | .inr q => 1 + diskLoops q.2.1.2.2 + diskLoops q.2.2

theorem peeling_weight_stats {p : ℕ} (q : PeelingData p) (x : ℝ) :
    peelingDataWeight x q =
      2 ^ peelingLoops q * ENNReal.ofReal x ^ peelingVolume q := by
  cases q with
  | inl q =>
    simp only [peelingDataWeight, Sum.elim_inl, bridgeDataWeight,
      diskWeight, peelingLoops, peelingVolume, pow_add]
    ring
  | inr q =>
    simp only [peelingDataWeight, Sum.elim_inr, faceDataWeight, filledRingWeight,
      diskWeight, peelingLoops, peelingVolume, pow_add, pow_one]
    ring

structure DiskDecomposition where
  equiv : ∀ p : ℕ, 0 < p → Disk p ≃ PeelingData p
  volume : ∀ (p : ℕ) (hp : 0 < p) (D : Disk p),
    diskVolume D = peelingVolume (equiv p hp D)
  loops : ∀ (p : ℕ) (hp : 0 < p) (D : Disk p),
    diskLoops D = peelingLoops (equiv p hp D)

theorem DiskDecomposition.weight (d : DiskDecomposition) (p : ℕ)
    (hp : 0 < p) (D : Disk p) (x : ℝ) :
    diskWeight x D = peelingDataWeight x (d.equiv p hp D) := by
  rw [peeling_weight_stats, diskWeight, d.volume p hp D, d.loops p hp D]

theorem DiskDecomposition.extended (d : DiskDecomposition)
    (p : ℕ) (hp : 1 ≤ p) (x : ℝ) :
    diskPartition p x =
      (∑ i ∈ Finset.range (p-1), diskPartition i x * diskPartition (p-2-i) x) +
      ∑' j : ℕ, gasketWeight (j+1) x * diskPartition (p+j-1) x :=
  disk_recursion_of_equiv (d.equiv p hp) x (fun D => d.weight p hp D x)

/-- Both bridge children have fewer edges, including zero-perimeter children. -/
theorem bridge_children_smaller {p : ℕ} (D : Disk p) (q : BridgeData p)
    (h : diskVolume D = peelingVolume (.inl q)) :
    diskEdges q.2.1 < diskEdges D ∧ diskEdges q.2.2 < diskEdges D := by
  have hi := q.1.isLt
  have hD := disk_volume_perimeter D
  have hA := disk_volume_perimeter q.2.1
  have hB := disk_volume_perimeter q.2.2
  dsimp only [peelingVolume] at h
  omega

/-- Removing a ring consumes at least one triangle, even for a monogon. -/
theorem face_children_smaller {p : ℕ} (hp : 0 < p) (D : Disk p) (q : FaceData p)
    (h : diskVolume D = peelingVolume (.inr q)) :
    diskEdges q.2.1.2.2 < diskEdges D ∧ diskEdges q.2.2 < diskEdges D := by
  have hD := disk_volume_perimeter D
  have hA := disk_volume_perimeter q.2.1.2.2
  have hB := disk_volume_perimeter q.2.2
  dsimp only [peelingVolume] at h
  omega

#print axioms DiskDecomposition.extended
#print axioms bridge_children_smaller
#print axioms face_children_smaller
end CriticalFK.P73
