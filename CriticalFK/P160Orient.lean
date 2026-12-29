import CriticalFK.S08StatementsPeeling
import CriticalFK.P71Disks
import CriticalFK.P74Fresh

/-! L5.10b, first two clauses: the exact product law of the fillings of an inverse
assembly, and the independent orientations. No hypothesis. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace CriticalFK.P160
open S08

theorem boltzmann_le_one (p : ℕ) (x : ℝ) : S03.boltzmannDisk p x univ ≤ 1 := by
  rw [P71.boltzmann_univ]
  exact ENNReal.inv_mul_le_one _

instance (p : ℕ) : IsFiniteMeasure (S03.criticalDisk p) :=
  ⟨(boltzmann_le_one p S03.X).trans_lt ENNReal.one_lt_top⟩

theorem orientations_of (n : ℕ) : IsProbabilityMeasure (orientations n) ∧
    ∀ I : Finset (Fin n), ∀ bits : Fin n → Bool,
      orientations n {o | ∀ i ∈ I, o i = bits i} = (1 / 2 : ℝ≥0∞) ^ I.card := by
  have hp : IsProbabilityMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false +
      (1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by
    simp [ENNReal.inv_two_add_inv_two]⟩
  refine ⟨by unfold orientations; infer_instance, fun I bits => ?_⟩
  have he : {o : Fin n → Bool | ∀ i ∈ I, o i = bits i} =
      univ.pi fun i => if i ∈ I then {bits i} else univ := by
    ext o
    simp only [mem_ofPred_eq, mem_univ_pi]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ I <;> simp [h]
  rw [he, orientations, Measure.pi_pi]
  have : ∀ i, ((1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true)
      (if i ∈ I then {bits i} else univ) = if i ∈ I then (1 / 2 : ℝ≥0∞) else 1 := by
    intro i
    split_ifs
    · cases bits i <;> simp
    · exact measure_univ
  simp only [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem X_pos : 0 < S03.X := by unfold S03.X; positivity

theorem partition_prod {n : ℕ} (ps : Fin n → ℕ) (x : ℝ) :
    ∏ i, S03.diskPartition (ps i) x =
      ∑' d : (∀ i, S03.Disk (ps i)), ∏ i, S03.diskWeight x (d i) := by
  have h : Measure.pi (fun i => P74.rawDisk (ps i) x) univ =
      ∏ i, S03.diskPartition (ps i) x := by
    rw [Measure.pi_univ]; exact Finset.prod_congr rfl fun i _ => P74.rawDisk_univ _ _
  rw [← h, ← Measure.tsum_indicator_apply_singleton _ _ MeasurableSet.univ]
  refine tsum_congr fun d => ?_
  rw [indicator_univ, Measure.pi_singleton]
  exact Finset.prod_congr rfl fun i _ => P74.rawDisk_singleton _ _ _

theorem assembly_law (p n : ℕ) (ps : Fin n → ℕ) (a : Assembly p n ps) (ha : a.Exact) :
    (S03.criticalDisk p).restrict a.event =
      (a.loopMultiplicity * ENNReal.ofReal S03.X ^ a.exposedTriangles *
        (∏ i, S03.diskPartition (ps i) S03.X) / S03.diskPartition p S03.X) •
          (Measure.pi (fun i => S03.criticalDisk (ps i))).map a.parent := by
  obtain ⟨hinj, hr, hw⟩ := ha
  refine Measure.ext_of_singleton fun D => ?_
  rw [Measure.restrict_apply (measurableSet_singleton D), Measure.smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton D)]
  by_cases hD : D ∈ a.event
  · obtain ⟨d, rfl⟩ : D ∈ range a.parent := hr ▸ hD
    have h1 : {a.parent d} ∩ a.event = {a.parent d} := by
      rw [inter_eq_left]; exact singleton_subset_iff.2 hD
    have h2 : a.parent ⁻¹' {a.parent d} = univ.pi fun i => {d i} := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_univ_pi, hinj.eq_iff, funext_iff]
    rw [h1, h2, Measure.pi_pi]
    simp only [S03.criticalDisk, P71.boltzmann_atom, hw]
    set c := a.loopMultiplicity * ENNReal.ofReal S03.X ^ a.exposedTriangles
    have hZ : ∀ i, S03.diskWeight S03.X (d i) ≤ S03.diskPartition (ps i) S03.X :=
      fun i => ENNReal.le_tsum (d i)
    have hpos : ∀ i, S03.diskPartition (ps i) S03.X ≠ 0 := fun i =>
      ((P71.weight_pos X_pos (d i)).trans_le (hZ i)).ne'
    by_cases ht : ∀ i, S03.diskPartition (ps i) S03.X ≠ ⊤
    · have h3 : (∏ i, S03.diskPartition (ps i) S03.X) *
          ∏ i, S03.diskWeight S03.X (d i) / S03.diskPartition (ps i) S03.X =
          ∏ i, S03.diskWeight S03.X (d i) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => ENNReal.mul_div_cancel (hpos i) (ht i)
      rw [← h3]
      simp only [div_eq_mul_inv]
      ring
    · have htop : S03.diskPartition p S03.X = ⊤ := by
        push Not at ht
        obtain ⟨i, hi⟩ := ht
        have hc : c * ∏ i, S03.diskPartition (ps i) S03.X = ⊤ := by
          have hc0 : c ≠ 0 := by
            intro h0
            have := hw d
            rw [h0, zero_mul] at this
            exact (P71.weight_pos X_pos (a.parent d)).ne' this
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), hi,
            ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => hpos j), ENNReal.mul_top hc0]
        rw [eq_top_iff, ← hc]
        calc c * ∏ i, S03.diskPartition (ps i) S03.X
            = c * ∑' x : (∀ i, S03.Disk (ps i)), ∏ i, S03.diskWeight S03.X (x i) := by
              rw [partition_prod]
          _ = ∑' x : (∀ i, S03.Disk (ps i)), S03.diskWeight S03.X (a.parent x) := by
              rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => (hw x).symm
          _ ≤ S03.diskPartition p S03.X :=
              ENNReal.tsum_comp_le_tsum_of_injective hinj _
      rw [htop]
      simp
  · have h1 : {D} ∩ a.event = ∅ := by simpa using hD
    have h2 : a.parent ⁻¹' {D} = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => hD ?_
      rw [← hr]; exact ⟨x, hx⟩
    rw [h1, h2]; simp

end CriticalFK.P160
