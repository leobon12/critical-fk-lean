import CriticalFK.P25Union
import InteractingSLE.Spec.Coupling.WholeFieldMarked
import InteractingSLE.Spec.Coupling.WFSLeafFreezeLocal
import InteractingSLE.Spec.Restart.DomainMarkovLocP
import InteractingSLE.WangWu.ReverseContactMartFilt2Union

/-! P1012: multiplication of avoidance kernels with both marks retained.
The multiplication concerns conditional probabilities given the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1012
open LQGMetric InteractingSLE InteractingSLE.LocalSets InteractingSLE.WholeField

theorem marked_avoidance_product {Ω : Type} {𝒢 𝒦 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
    (hA : Measurable[𝒢, hittingSigma] A)
    (hB : Measurable[𝒦, hittingSigma] B)
    (ha : IsHistoryAvoidanceLocal 𝒢 A h P)
    (hb : IsHistoryAvoidanceLocal 𝒦 B h P)
    (hi : CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P)
    (U : TopologicalSpace.Opens ℂ)
    (M : DistOn upperHalfPlaneOpens → DistOn upperHalfPlaneOpens)
    (hU : (U : Set ℂ) ⊆ QuantumZipper.H) (hM : Measurable M)
    (hd : GFF.IsMarkovDecomposition U upperHalfPlaneOpens h (fun ω => M (h ω)) P)
    (F₁ F₂ : Set Ω) (hF₁ : MeasurableSet[𝒢] F₁) (hF₂ : MeasurableSet[𝒦] F₂) :
    ∃ q : DistOn upperHalfPlaneOpens → ℝ, Measurable q ∧
      P⟦{ω | Disjoint (A ω ∪ B ω) (U : Set ℂ)} ∩ (F₁ ∩ F₂) |
          MeasurableSpace.comap h inferInstance⟧ =ᵐ[P]
        fun ω => q (markovCompl M (h ω)) := by
  obtain ⟨q₁, hq₁, he₁⟩ := ha U M hU hM hd F₁ hF₁
  obtain ⟨q₂, hq₂, he₂⟩ := hb U M hU hM hd F₂ hF₂
  refine ⟨fun x => q₁ x * q₂ x, hq₁.mul hq₂, ?_⟩
  have hE₁ := (hA (measurableSet_avoid U.isOpen hU)).inter hF₁
  have hE₂ := (hB (measurableSet_avoid U.isOpen hU)).inter hF₂
  have he : {ω | Disjoint (A ω ∪ B ω) (U : Set ℂ)} ∩ (F₁ ∩ F₂) =
      ({ω | Disjoint (A ω) (U : Set ℂ)} ∩ F₁) ∩
        ({ω | Disjoint (B ω) (U : Set ℂ)} ∩ F₂) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, disjoint_union_left]
    tauto
  rw [he]
  exact (hi _ _ hE₁ hE₂).trans (he₁.mul he₂)

/-- A full `LSet` record supplies marked avoidance, including arbitrary
events of the record. No determination of the record by the field is used. -/
theorem historyLocal_of_lset {Ω : Type} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h g : Ω → DistOn upperHalfPlaneOpens} {A : Ω → Set ℂ}
    {v : Ω → ℂ → ℝ} (hh : Measurable h) (hA : P25.LSet 𝒢 P h A g v) :
    IsHistoryAvoidanceLocal 𝒢 A h P :=
  WFS.isHistoryAvoidanceLocal_of_retainedKernel hA.le hh hA.meas
    (Eventually.of_forall hA.rel) hA.harmonicDist
    (Restart.DomainMarkov.condExp_cexp_eq_rangeKerCF hA.le hh hA.gm hA.cond)

/-- The complete two records are retained in the avoidance criterion. -/
theorem historyLocal_union {Ω : Type} {𝒢 𝒦 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h gA gB : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
    {vA vB : Ω → ℂ → ℝ} (hh : Measurable h)
    (hA : P25.LSet 𝒢 P h A gA vA) (hB : P25.LSet 𝒦 P h B gB vB)
    (hi : CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P) :
    IsHistoryAvoidanceLocal (𝒢 ⊔ 𝒦) (fun ω => A ω ∪ B ω) h P :=
  WangWu.isHistoryAvoidanceLocal_union hA.le hB.le le_rfl le_rfl
    hA.meas hB.meas hi (historyLocal_of_lset hh hA) (historyLocal_of_lset hh hB)

/-- The union law with its germ and both full records. Removing the added
germ still requires a mean measurable for the exact joined record. -/
theorem union_germ_record {Ω : Type} {𝒢 𝒦 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h gA gB : Ω → DistOn upperHalfPlaneOpens} {A B : Ω → Set ℂ}
    {vA vB : Ω → ℂ → ℝ}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    (hA : P25.LSet 𝒢 P h A gA vA) (hB : P25.LSet 𝒦 P h B gB vB)
    (hi : CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P) :
    ∃ g : Ω → DistOn upperHalfPlaneOpens,
      Measurable[germSigma (fun ω => A ω ∪ B ω) h] g ∧
      (∀ᵐ ω ∂P, IsHarmonicDistOn (g ω) (QuantumZipper.H \ (A ω ∪ B ω))) ∧
      IsCondZeroBoundaryGFF P
        (germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦))
        (fun ω => QuantumZipper.H \ (A ω ∪ B ω)) (fun ω => h ω - g ω) := by
  apply Sec7.Lemma72C.exists_germLaw_of_isHistoryAvoidanceLocal hh
    (measurable_union_hitting (hA.meas.mono hA.le le_rfl) (hB.meas.mono hB.le le_rfl))
    (sup_le hA.le hB.le) (historyLocal_union hh.measurable hA hB hi)
  filter_upwards [] with ω
  refine ⟨union_subset (hA.rel ω).1 (hB.rel ω).1, ?_⟩
  have he : QuantumZipper.H \ (A ω ∪ B ω) =
      (QuantumZipper.H \ A ω) ∩ (QuantumZipper.H \ B ω) := by
    ext z
    simp only [mem_diff, mem_union, mem_inter_iff]
    tauto
  rw [he]
  exact (hA.rel ω).2.inter (hB.rel ω).2

end CriticalFK.P1012
