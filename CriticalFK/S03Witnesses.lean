import CriticalFK.S03DefsGluing
import CriticalFK.S03DefsAnalytic
import CriticalFK.S03DefsFresh
import CriticalFK.ST1WitnessLaw
import CriticalFK.F10BinomialKernel

/-! Small kernel-checked tests of the actual definitions. No paper lemma is
used as an assumption; these witnesses have complete proofs. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.S03

theorem disk_zero_unique (D : Disk 0) : D = pointDisk := by
  rcases D with a | a
  · cases a with | mk u h => cases u; rfl
  · exact (Nat.not_lt_zero _ a.2.property.1).elim

instance diskZeroUnique : Unique (Disk 0) where
  default := pointDisk
  uniq := disk_zero_unique

theorem diskPartition_zero (x : ℝ) : diskPartition 0 x = 1 := by
  simp [diskPartition, diskWeight, diskLoops, diskVolume, (show (default : Disk 0) = pointDisk from rfl), pointDisk]

theorem boltzmannDisk_zero (x : ℝ) : boltzmannDisk 0 x = Measure.dirac pointDisk := by
  simp [boltzmannDisk, diskPartition_zero, diskWeight, diskLoops, diskVolume,
    (show (default : Disk 0) = pointDisk from rfl), pointDisk]

theorem point_mass_one : criticalDisk 0 {pointDisk} = 1 := by
  simp [criticalDisk, boltzmannDisk_zero]

theorem X_sq : X^2 = (1:ℝ)/32 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  dsimp [X]
  rw [div_pow, mul_pow, h]
  norm_num

theorem normalizedZ_one : normalizedZ 1 = (3:ℝ)/8 := by
  have hz : Z 1 = 12 := by simp [Z, ST1.partitionFunction_one]
  norm_num [normalizedZ, hz, X_sq]

theorem ringKernel_zero (l : ℕ) : ringKernel 0 l = (1/2:ℝ)^l := by
  simp [ringKernel]

theorem ringKernel_mass_two (k : ℕ) : HasSum (ringKernel k) 2 := by
  have hh := (F10.hasSum_nbKernel k).mul_left (2:ℝ≥0)
  have hh' := NNReal.hasSum_coe.mpr hh
  convert hh' using 1
  · ext l
    simp only [ringKernel, F10.nbKernel, NNReal.coe_mul, NNReal.coe_pow,
      NNReal.coe_natCast, NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one]
    rw [Nat.add_comm l k, pow_succ]
    ring
  · norm_num

theorem ringWord_empty_card : Fintype.card (RingWord 0 0) = 1 := by
  decide

theorem bridge_tie_factor (m i : ℕ) (h : 2*i+2=m) :
    peelProbability m (.bridge i) = cStar^(-2:ℤ)*f i*f (m-i-2)/f m := by
  simp [peelProbability, h]

theorem negative_remaining (n k l : ℕ) (h : 2*n < k+l) :
    volumeConstraint n k l = ∅ := by
  ext D
  simp only [volumeConstraint, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  intro he
  dsimp [remainingVolume] at he
  have hD := Int.natCast_nonneg (diskVolume D.1)
  have hE := Int.natCast_nonneg (diskVolume D.2)
  omega

theorem density_zero_nonpositive (s y : ℝ) (hy : y ≤ 0) : d s y = 0 := by
  simp [d, not_lt.mpr hy]

theorem density_positive (s y : ℝ) (hs : 0 < s) (hy : 0 < y) : 0 < d s y := by
  simp only [d, if_pos hy]
  positivity

#print axioms disk_zero_unique
#print axioms diskPartition_zero
#print axioms boltzmannDisk_zero
#print axioms point_mass_one
#print axioms X_sq
#print axioms normalizedZ_one
#print axioms ringKernel_mass_two
#print axioms negative_remaining
end CriticalFK.S03
