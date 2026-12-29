import CriticalFK.P1071Descent

/-! The exact target reduced to scalar observability of the union mean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical ENNReal
namespace CriticalFK.P1071
open LQGMetric InteractingSLE InteractingSLE.LocalSets

def UnionMeanRecorded : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h gA gB g : Ω → DistOn upperHalfPlaneOpens) (A B : Ω → Set ℂ)
    (vA vB : Ω → ℂ → ℝ),
    IsZeroBoundaryGFF upperHalfPlaneOpens h P →
    P25.LSet 𝒢 P h A gA vA → P25.LSet 𝒦 P h B gB vB →
    CondIndepEv (MeasurableSpace.comap h inferInstance) 𝒢 𝒦 P →
    Measurable[germSigma (fun ω => A ω ∪ B ω) h] g →
    (∀ᵐ ω ∂P, IsHarmonicDistOn (g ω) (QuantumZipper.H \ (A ω ∪ B ω))) →
    IsCondZeroBoundaryGFF P (germSigma (fun ω => A ω ∪ B ω) h ⊔ (𝒢 ⊔ 𝒦))
      (fun ω => QuantumZipper.H \ (A ω ∪ B ω)) (fun ω => h ω - g ω) →
    ∀ φ : TestOn upperHalfPlaneOpens, ∃ X : Ω → ℝ,
      Measurable[𝒢 ⊔ 𝒦] X ∧ (fun ω => g ω φ) =ᵐ[P] X

theorem Gap1_outline (hm : UnionMeanRecorded) : P1012.Gap1 := by
  intro Ω 𝒢 𝒦 mΩ P hP h A B gA gB vA vB hh hA hB hi hs
  obtain ⟨g, hgm, hgh, hgc⟩ := P1012.union_germ_record hh hA hB hi
  have hCm := measurable_union_hitting (hA.meas.mono hA.le le_rfl)
    (hB.meas.mono hB.le le_rfl)
  have hAJ : Measurable[𝒢 ⊔ 𝒦, hittingSigma] A := hA.meas.mono le_sup_left le_rfl
  have hBJ : Measurable[𝒢 ⊔ 𝒦, hittingSigma] B := hB.meas.mono le_sup_right le_rfl
  have hCJ : Measurable[𝒢 ⊔ 𝒦, hittingSigma] (fun ω => A ω ∪ B ω) := by
    let _ : MeasurableSpace Ω := 𝒢 ⊔ 𝒦
    exact measurable_union_hitting hAJ hBJ
  refine descend (mΩ := mΩ) le_sup_right
    (sup_le (germSigma_le hCm hh.measurable) (sup_le hA.le hB.le))
    hCJ ?_
    (hm Ω 𝒢 𝒦 P h gA gB g A B vA vB hh hA hB hi hgm hgh hgc) hgh hgc hs
  intro ω
  refine ⟨union_subset (hA.rel ω).1 (hB.rel ω).1, ?_⟩
  have he : QuantumZipper.H \ (A ω ∪ B ω) =
      (QuantumZipper.H \ A ω) ∩ (QuantumZipper.H \ B ω) := by
    ext z
    simp only [Set.mem_sdiff, mem_union, mem_inter_iff]
    tauto
  rw [he]
  exact (hA.rel ω).2.inter (hB.rel ω).2

end CriticalFK.P1071
