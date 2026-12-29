import CriticalFK.S49Statements1
import CriticalFK.P170Loops

/-! The local loop observation used in Q19b is Borel. Restriction retains
every nonconstant loop contained in the window, with its multiplicity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal

namespace CriticalFK.P606
open ST3

theorem measurableSet_trace_subset {A : Set Sphere} (hA : IsOpen A) :
    MeasurableSet {a : Loop | a.trace ⊆ A} := by
  convert (P170.isOpen_miss hA.isClosed_compl.isCompact).measurableSet using 1
  ext a
  exact disjoint_compl_right_iff_subset.symm

theorem counting_within_apply {A : Set Sphere} (Γ : LoopCollection)
    {B : Set Loop} (hB : MeasurableSet B) :
    P13.counting (S49.within A Γ) B =
      loopSum Γ ({a : Loop | a.trace ⊆ A}.indicator (B.indicator 1)) := by
  rw [P13.counting_apply _ hB, P13.loopSum_eq, P13.loopSum_eq]
  apply tsum_congr
  intro a
  by_cases ha : a.val.trace ⊆ A <;> simp [S49.within, ha]

theorem within_measurable {A : Set Sphere} (hA : IsOpen A) :
    Measurable (S49.within A) := by
  have hc : Measurable (fun Γ => P13.counting (S49.within A Γ)) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    simp only [counting_within_apply _ hB]
    exact loopSum_measurable _
      ((measurable_one.indicator hB).indicator (measurableSet_trace_subset hA))
  convert P13.recoverCollection_measurable.comp hc using 1
  funext Γ
  exact (P13.recoverCollection_counting (S49.within A Γ)).symm

theorem within_eq_iff {A : Set Sphere} {Γ Δ : LoopCollection} :
    S49.within A Γ = S49.within A Δ ↔
      ∀ a : NonconstantLoop, a.val.trace ⊆ A → Γ.multiplicity a = Δ.multiplicity a := by
  constructor
  · intro h a ha
    have he := congrArg (fun Ξ : LoopCollection => Ξ.multiplicity a) h
    simpa [S49.within, ha] using he
  · intro h
    unfold S49.within
    congr 1
    funext a
    by_cases ha : a.val.trace ⊆ A
    · simpa [ha] using h a ha
    · simp [ha]

theorem within_ne_iff {A : Set Sphere} {Γ Δ : LoopCollection} :
    S49.within A Γ ≠ S49.within A Δ ↔
      ∃ a : NonconstantLoop, a.val.trace ⊆ A ∧ Γ.multiplicity a ≠ Δ.multiplicity a := by
  simp only [ne_eq, within_eq_iff, not_forall, exists_prop]

theorem measurableSet_local_disagreement {A : Set Sphere} (hA : IsOpen A) :
    MeasurableSet {p : LoopCollection × LoopCollection |
      ∃ a : NonconstantLoop, a.val.trace ⊆ A ∧
        p.1.multiplicity a ≠ p.2.multiplicity a} := by
  have := collection_polish
  simp only [← within_ne_iff]
  exact (measurableSet_eq_fun ((within_measurable hA).comp measurable_fst)
    ((within_measurable hA).comp measurable_snd)).compl

theorem disk_isOpen (r : ℝ) : IsOpen (S43.disk r) := by
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball

#print axioms within_measurable
#print axioms measurableSet_local_disagreement

end CriticalFK.P606
