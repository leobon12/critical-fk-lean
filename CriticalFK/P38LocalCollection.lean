import CriticalFK.P38Matching
import CriticalFK.P13Counting
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! Restriction of a loop collection retains all copies of every loop whose
trace lies in the window. Its Borel measurability makes the exact agreement
event in S43.WholePlaneLocalCoupling a measurable event. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

local instance localCollectionLoopPolish : PolishSpace Loop := loop_polish
local instance localCollectionCollectionPolish : PolishSpace LoopCollection := collection_polish
local instance localCollectionParamMeas : MeasurableSpace ParametrizedLoop := borel ParametrizedLoop
local instance localCollectionParamBorel : BorelSpace ParametrizedLoop := ⟨rfl⟩

def filterCollection (A : Set Loop) (Γ : LoopCollection) : LoopCollection :=
  subcollection Γ (fun a => if a.val ∈ A then Γ.multiplicity a else 0)
    (by intro a; split_ifs <;> omega)

theorem filterCollection_multiplicity (A : Set Loop) (Γ : LoopCollection)
    (a : NonconstantLoop) :
    (filterCollection A Γ).multiplicity a =
      if a.val ∈ A then Γ.multiplicity a else 0 := rfl

theorem counting_filterCollection {A : Set Loop} (hA : MeasurableSet A)
    (Γ : LoopCollection) :
    P13.counting (filterCollection A Γ) = (P13.counting Γ).restrict A := by
  ext B hB
  rw [Measure.restrict_apply hB, P13.counting_apply _ hB,
    P13.counting_apply _ (hB.inter hA), P13.loopSum_eq, P13.loopSum_eq]
  apply tsum_congr
  intro a
  by_cases ha : a.val ∈ A <;> by_cases hb : a.val ∈ B <;>
    simp [filterCollection_multiplicity, ha, hb]

theorem measurable_filterCollection {A : Set Loop} (hA : MeasurableSet A) :
    Measurable (filterCollection A) := by
  have hm : Measurable (fun M : Measure Loop => M.restrict A) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [Measure.restrict_apply hB]
    exact Measure.measurable_coe (hB.inter hA)
  have he : filterCollection A = fun Γ =>
      P13.recoverCollection ((P13.counting Γ).restrict A) := by
    funext Γ
    rw [← counting_filterCollection hA, P13.recoverCollection_counting]
  rw [he]
  exact P13.recoverCollection_measurable.comp (hm.comp P13.counting_measurable)

theorem collection_ext {Γ Δ : LoopCollection}
    (h : ∀ a, Γ.multiplicity a = Δ.multiplicity a) : Γ = Δ := by
  cases Γ
  cases Δ
  congr 1
  exact funext h

theorem filterCollection_eq_iff (A : Set Loop) (Γ Δ : LoopCollection) :
    filterCollection A Γ = filterCollection A Δ ↔
      ∀ a : NonconstantLoop, a.val ∈ A → Γ.multiplicity a = Δ.multiplicity a := by
  constructor
  · intro he a ha
    have := congrArg (fun C : LoopCollection => C.multiplicity a) he
    simpa only [filterCollection_multiplicity, if_pos ha] using this
  · intro h
    apply collection_ext
    intro a
    by_cases ha : a.val ∈ A
    · simp only [filterCollection_multiplicity, if_pos ha, h a ha]
    · simp only [filterCollection_multiplicity, if_neg ha]

theorem measurableSet_trace_subset_open {U : Set Sphere} (hU : IsOpen U) :
    MeasurableSet {a : Loop | a.trace ⊆ U} := by
  apply (loopOf_continuous.measurable.measurableSet_preimage_iff_of_surjective
    (show Function.Surjective loopOf from Quot.mk_surjective)).mp
  have he : loopOf ⁻¹' {a : Loop | a.trace ⊆ U} =
      {η : ParametrizedLoop | MapsTo η univ U} := by
    ext η
    simp only [mem_preimage, mem_ofPred_eq, trace_loopOf, range_subset_iff, mapsTo_univ_iff]
  rw [he]
  exact (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU).measurableSet

def localCollection (U : Set Sphere) : LoopCollection → LoopCollection :=
  filterCollection {a | a.trace ⊆ U}

theorem measurable_localCollection {U : Set Sphere} (hU : IsOpen U) :
    Measurable (localCollection U) :=
  measurable_filterCollection (measurableSet_trace_subset_open hU)

theorem localCollection_ne_iff (U : Set Sphere) (Γ Δ : LoopCollection) :
    localCollection U Γ ≠ localCollection U Δ ↔
      ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧ Γ.multiplicity a ≠ Δ.multiplicity a := by
  simp only [localCollection, ne_eq, filterCollection_eq_iff,
    mem_ofPred_eq, not_forall, exists_prop]

theorem measurableSet_local_discrepancy {U : Set Sphere} (hU : IsOpen U) :
    MeasurableSet {p : LoopCollection × LoopCollection |
      ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧ p.1.multiplicity a ≠ p.2.multiplicity a} := by
  have he : {p : LoopCollection × LoopCollection |
      ∃ a : NonconstantLoop, a.val.trace ⊆ U ∧ p.1.multiplicity a ≠ p.2.multiplicity a} =
      {p | localCollection U p.1 ≠ localCollection U p.2} := by
    ext p
    exact (localCollection_ne_iff U p.1 p.2).symm
  rw [he]
  exact (measurableSet_eq_fun ((measurable_localCollection hU).comp measurable_fst)
    ((measurable_localCollection hU).comp measurable_snd)).compl

theorem filterCollection_filter (A B : Set Loop) (Γ : LoopCollection) :
    filterCollection A (filterCollection B Γ) = filterCollection (A ∩ B) Γ := by
  apply collection_ext
  intro a
  by_cases ha : a.val ∈ A <;> by_cases hb : a.val ∈ B <;>
    simp [filterCollection_multiplicity, ha, hb]

theorem localCollection_mono {U V : Set Sphere} (hUV : U ⊆ V) (Γ : LoopCollection) :
    localCollection U (localCollection V Γ) = localCollection U Γ := by
  rw [localCollection, localCollection, filterCollection_filter]
  congr 1
  exact inter_eq_left.2 fun _ ha => ha.trans hUV

#print axioms measurable_localCollection
#print axioms measurableSet_local_discrepancy

end CriticalFK.P38
