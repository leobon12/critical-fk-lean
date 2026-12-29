import CriticalFK.S48StatementsSphere
import CriticalFK.P191Window
import CriticalFK.P192Length

/-! P495: normalization and window restriction on the actual cut-record space. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S08 S09 S48

theorem map_normalized {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) {f : E → F} (hf : Measurable f) :
    (normalizedFinite μ).map f = normalizedFinite (μ.map f) := by
  rw [normalizedFinite, Measure.map_smul _ hf.aemeasurable, normalizedFinite,
    Measure.map_apply hf MeasurableSet.univ, preimage_univ]

def recordPair (r : CutRecord) : PairSample := (r.2.1, r.2.2.2)

theorem measurable_recordPair : Measurable recordPair := by
  unfold recordPair
  fun_prop

def recordWindow (J : Measure CutRecord) (a b : ℝ) : Measure CutRecord :=
  J.restrict {r | a ≤ r.2.1.1.1 ∧ r.2.1.1.1 ≤ b}

theorem recordWindow_pair {J : Measure CutRecord}
    (hJ : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) (a b : ℝ) :
    (recordWindow J a b).map recordPair = S48.pairWindow a b := by
  have hm : Measurable (fun z : PairSample => z.1.1.1) := by fun_prop
  have hW : MeasurableSet {z : PairSample | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b} := by
    exact (measurableSet_le measurable_const hm).inter
      (measurableSet_le hm measurable_const)
  change (J.restrict (recordPair ⁻¹' {z : PairSample | a ≤ z.1.1.1 ∧ z.1.1.1 ≤ b})).map
    recordPair = _
  rw [← Measure.restrict_map measurable_recordPair hW, hJ]
  rfl

theorem normalized_recordWindow_pair {J : Measure CutRecord}
    (hJ : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) (a b : ℝ) :
    (normalizedFinite (recordWindow J a b)).map recordPair =
      normalizedFinite (S48.pairWindow a b) := by
  rw [map_normalized _ measurable_recordPair, recordWindow_pair hJ]

/-- The cut identity and the intrinsic boundary reading identify the central length
on the record space itself. No measurability of the intrinsic length is assumed. -/
theorem record_length {J : Measure CutRecord}
    (hJ : J.map recordPair = decoratedPairLaw (quantumPairLaw 2 criticalPalmConstant)
      (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection))
    (hv : ∀ᵐ r ∂J, r.Valid 2) :
    ∀ᵐ r ∂J, intrinsicLength r.1.1 r.1.2.2.1 = r.2.1.1.1 := by
  obtain ⟨hσ, hp⟩ := P189.pair_facts P192.intrinsic_version_closed
  have hproper : ∀ᵐ r ∂J, ProperPair r.2.1 := by
    apply ae_of_ae_map measurable_recordPair.aemeasurable
      (p := fun z : PairSample => ProperPair z.1)
    rw [hJ]
    exact Measure.quasiMeasurePreserving_fst.ae hp
  filter_upwards [hv, hproper] with r hr hp
  exact P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ hr.1 hp

#print axioms map_normalized
#print axioms normalized_recordWindow_pair
#print axioms record_length
end CriticalFK.P495
