import CriticalFK.P71Invariance
import CriticalFK.S03StatementsCombinatorics
import CriticalFK.S03StatementsAnalytic
import CriticalFK.S03StatementsVolume
import Mathlib.Data.PNat.Interval

/-! Incidence count `2 e = p + 3 N`, finiteness of the coefficients, the expansion of the
partition function, the parity of the volume, and the normalization of the Boltzmann law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P71
open ST1 S03

/-- Every dart lies in exactly one face. -/
theorem sum_faceDegree {e : ℕ+} (M : PlanarMap e) :
    ∑ f : Face M.val, faceDegree M f = 2 * (e : ℕ) := by
  have h := Finset.card_eq_sum_card_fiberwise (f := faceOf M) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  calc ∑ f : Face M.val, faceDegree M f = (Finset.univ : Finset (Dart e)).card := h.symm
    _ = 2 * (e : ℕ) := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

theorem disk_incidence {e : ℕ+} {p : ℕ} {T : Decorated e} (hT : IsDisk p T) :
    2 * (e : ℕ) = p + 3 * (Fintype.card (Face T.1.val) - 1) := by
  obtain ⟨-, h1, -, h3, -⟩ := hT
  rw [← sum_faceDegree T.1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (faceOf T.1 (root e))),
    h1, Finset.sum_congr rfl fun f hf => (h3 f (Finset.ne_of_mem_erase hf)).1,
    Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    smul_eq_mul, mul_comm 3]

theorem positive_incidence {p : ℕ} (T : PositiveDisk p) :
    2 * (T.1 : ℕ) = p + 3 * diskVolume (.inr T : Disk p) := disk_incidence T.2.property

theorem finite_volume (p N : ℕ) : {D : Disk p | diskVolume D = N}.Finite := by
  let K : ℕ+ := ⟨p + 3 * N + 1, Nat.succ_pos _⟩
  have hfin : (Set.range (Sum.inl : {u : Unit // p = 0} → Disk p) ∪
      ⋃ e ∈ Finset.Icc 1 K,
        Set.range (fun T : {T : ST1.F e // IsDisk p (representative T)} =>
          (.inr ⟨e, T⟩ : Disk p))).Finite :=
    (Set.finite_range _).union
      ((Finset.Icc 1 K).finite_toSet.biUnion fun e _ => Set.finite_range _)
  refine hfin.subset ?_
  rintro (u | ⟨e, T⟩) hD
  · exact Or.inl ⟨u, rfl⟩
  · refine Or.inr (Set.mem_iUnion₂.2 ⟨e, Finset.mem_Icc.2 ⟨one_le, ?_⟩, T, rfl⟩)
    have h := positive_incidence (⟨e, T⟩ : PositiveDisk p)
    have hD' : diskVolume (.inr ⟨e, T⟩ : Disk p) = N := hD
    rw [hD'] at h
    change (e : ℕ) ≤ p + 3 * N + 1
    change 2 * (e : ℕ) = _ at h
    omega

theorem coefficient_nat (p N : ℕ) : ∃ a : ℕ, diskCoefficient p N = a := by
  refine ⟨∑ D ∈ (finite_volume p N).toFinset, 2 ^ diskLoops D, ?_⟩
  rw [diskCoefficient, tsum_eq_sum (s := (finite_volume p N).toFinset)]
  · push_cast
    refine Finset.sum_congr rfl fun D hD => ite_eq_left ?_
    simpa using hD
  · intro D hD
    exact ite_eq_right (by simpa using hD)

theorem partition_expansion (p : ℕ) (x : ℝ) :
    diskPartition p x = ∑' N : ℕ, diskCoefficient p N * ENNReal.ofReal x ^ N := by
  simp only [diskCoefficient, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun D => ?_
  rw [tsum_eq_single (diskVolume D)]
  · rw [ite_eq_left rfl, diskWeight]
  · intro N hN
    rw [ite_eq_right hN.symm, zero_mul]

theorem disk_zero (D : Disk 0) : D = pointDisk := by
  rcases D with ⟨u, h⟩ | T
  · rfl
  · exact (Nat.not_lt_zero _ T.2.property.1).elim

theorem partition_zero (x : ℝ) : diskPartition 0 x = 1 := by
  rw [diskPartition, tsum_eq_single pointDisk fun D h => (h (disk_zero D)).elim]
  simp [diskWeight, diskLoops, diskVolume, pointDisk]

theorem sum_atom {p : ℕ} (x : ℝ) (D : Disk p) :
    Measure.sum (fun D => diskWeight x D • Measure.dirac D) {D} = diskWeight x D := by
  rw [Measure.sum_apply _ (measurableSet_singleton D), tsum_eq_single D]
  · simp
  · intro E hE
    simp [hE]

theorem boltzmann_atom {p : ℕ} (x : ℝ) (D : Disk p) :
    boltzmannDisk p x {D} = diskWeight x D / diskPartition p x := by
  rw [boltzmannDisk, Measure.smul_apply, sum_atom, smul_eq_mul, mul_comm, div_eq_mul_inv]

theorem boltzmann_univ (p : ℕ) (x : ℝ) :
    boltzmannDisk p x univ = (diskPartition p x)⁻¹ * diskPartition p x := by
  rw [boltzmannDisk, Measure.smul_apply, Measure.sum_apply _ MeasurableSet.univ, smul_eq_mul]
  simp [diskPartition]

theorem boltzmann_zero (x : ℝ) : boltzmannDisk 0 x = Measure.dirac pointDisk := by
  refine Measure.ext_of_singleton fun D => ?_
  rw [disk_zero D, boltzmann_atom, partition_zero]
  simp [diskWeight, diskLoops, diskVolume, pointDisk]

theorem U3_disk_of : S03.U3_disk :=
  ⟨coefficient_nat, fun _ => ⟨inferInstance, measurable_of_countable _, measurable_of_countable _⟩,
    disk_zero, fun x => ⟨partition_zero x, boltzmann_zero x⟩, fun _ _ _ hT => disk_coloring hT,
    fun _ _ _ _ h => ⟨⟨isDisk_of_isom h, isDisk_of_isom (isom_symm h)⟩,
      ⟨isColoredSphere_of_isom h, isColoredSphere_of_isom (isom_symm h)⟩, loopCount_isom h⟩,
    fun p x _ => partition_expansion p x⟩

theorem volume_mod_two {p : ℕ} (D : Disk p) : (diskVolume D : ℤ) % 2 = (p : ℤ) % 2 := by
  rcases D with ⟨u, h⟩ | T
  · subst h; rfl
  · have h := positive_incidence T
    omega

theorem volume_parity_of : S03.volume_parity := by
  intro p j hj
  have hm : Measurable fun D : Disk p => (diskVolume D : ℤ) := measurable_of_countable _
  have he : (fun D : Disk p => (diskVolume D : ℤ)) ⁻¹' {j} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun D hD => ?_
    have hD' : (diskVolume D : ℤ) = j := hD
    have := volume_mod_two D
    omega
  rw [volumeMass, volumeLaw, Measure.map_apply hm (measurableSet_singleton j), he,
    measure_empty, ENNReal.toReal_zero]

theorem weight_mono {p : ℕ} {x y : ℝ} (h : x ≤ y) (D : Disk p) :
    diskWeight x D ≤ diskWeight y D :=
  mul_le_mul_right (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal h) _) _

theorem weight_pos {p : ℕ} {x : ℝ} (hx : 0 < x) (D : Disk p) : 0 < diskWeight x D :=
  ENNReal.mul_pos (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ (ENNReal.ofReal_pos.2 hx).ne')

theorem boltzmann_probability_of (hc : S03.U3_criticalDisk) : S03.boltzmann_probability := by
  intro p x hx hX
  obtain ⟨hpos, hfin, -⟩ := hc.1 p
  have hne : Nonempty (Disk p) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [diskPartition] at hpos
  obtain ⟨D₀⟩ := hne
  have h0 : 0 < diskPartition p x := (weight_pos hx D₀).trans_le (ENNReal.le_tsum D₀)
  have ht : diskPartition p x ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum (weight_mono hX))
  exact ⟨h0, ht, ⟨by rw [boltzmann_univ, ENNReal.inv_mul_cancel h0.ne' ht]⟩, boltzmann_atom x⟩

end CriticalFK.P71
