import CriticalFK.P570Record
import CriticalFK.I01StatementsActual9

/-! P570: `I01.OrdinaryStandardTransfer`, p.156. A standard extraction along a subsequence has the same law of the
record (area, height, limits of the tested costs), and the two optimal factors only depend on this law. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

theorem ae_map_null {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Rec} (hX : AEMeasurable X μ)
    {S : Set Rec} (hS : NullMeasurableSet S (μ.map X)) : (∀ᵐ ω ∂μ, X ω ∈ S) ↔ ∀ᵐ z ∂μ.map X, z ∈ S := by
  have h : μ.map X Sᶜ = μ (X ⁻¹' Sᶜ) := Measure.map_apply₀ hX hS.compl
  rw [ae_iff, ae_iff]
  change μ (X ⁻¹' Sᶜ) = 0 ↔ μ.map X Sᶜ = 0
  rw [h]

/-- An event which reads the record has probability one for both extractions or for none. -/
theorem ae_transfer {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
    {X : Ω → Rec} {Y : Ω' → Rec} (hX : AEMeasurable X μ) (hY : AEMeasurable Y ν) (h : μ.map X = ν.map Y)
    {S : Set Rec} (hS : NullMeasurableSet S (μ.map X)) {p : Ω → Prop} {q : Ω' → Prop}
    (hp : ∀ᵐ ω ∂μ, p ω ↔ X ω ∈ S) (hq : ∀ᵐ ω ∂ν, q ω ↔ Y ω ∈ S) : (∀ᵐ ω ∂μ, p ω) ↔ ∀ᵐ ω ∂ν, q ω := by
  have e1 : (∀ᵐ ω ∂μ, X ω ∈ S) ↔ ∀ᵐ z ∂μ.map X, z ∈ S := ae_map_null hX hS
  have e2 : (∀ᵐ ω ∂ν, Y ω ∈ S) ↔ ∀ᵐ z ∂ν.map Y, z ∈ S := ae_map_null hY (h ▸ hS)
  rw [Filter.eventually_congr hp, Filter.eventually_congr hq, e1, e2, h]

theorem OrdinaryStandardTransfer_of (h1 : CriticalFK.S01.P2_9)
    (h2 : CriticalFK.I01.OrdinaryStandardExtractionExists) : CriticalFK.I01.OrdinaryStandardTransfer := by
  intro ξ D hD Ω _ x hdiv
  obtain ⟨x, hx, hxt⟩ := x
  obtain ⟨Ω', m', s', y, r, hr, hi, hu, hy, hyt⟩ := h2 x.index x.unit hx.1 hx.2.2.1
  obtain ⟨ρ, hρ, hρs⟩ := P705.state_reader h1
  obtain ⟨a1, a2, a3⟩ := record_law hx hy hr hi hu ξ.val
  have := hx.2.1
  have hM := recMetric_measurable hρ hD
  refine ⟨Ω', m', s', ⟨y, hy, hyt⟩, ?_, ?_, ?_⟩
  · have h3 : (y.passage ξ.val 0).denominator = (x.passage ξ.val 0).denominator ∘ r := by
      funext j
      simp only [OrdinaryData.passage, hu, Function.comp_apply]
    change Tendsto (y.passage ξ.val 0).denominator atTop atTop
    rw [h3]
    exact Tendsto.comp hdiv hr.tendsto_atTop
  · have h3 (C : ℝ≥0) : S17.Upper y.law (y.passage ξ.val 0) (y.metric ξ D) C ↔
        S17.Upper x.law (x.passage ξ.val 0) (x.metric ξ D) C :=
      (ae_transfer a1 a2 a3 (upper_null hM C _) (upper_record hx hρs ξ D C) (upper_record hy hρs ξ D C)).symm
    change S18.upperOptimum _ = S18.upperOptimum _
    congr 1
    funext C
    refine propext (exists_congr fun a => and_congr_right fun _ => ?_)
    simp only [OrdinaryData.comparison, S18.comparisonOf, mem_singleton_iff, forall_eq]
    exact h3 a
  · have h3 (c : ℝ≥0) : S17.Lower y.law (y.passage ξ.val 0) (y.metric ξ D) c ↔
        S17.Lower x.law (x.passage ξ.val 0) (x.metric ξ D) c :=
      (ae_transfer a1 a2 a3 (lower_measurable hM c).nullMeasurableSet (lower_record hx hρs ξ D c)
        (lower_record hy hρs ξ D c)).symm
    change S18.lowerOptimum _ = S18.lowerOptimum _
    congr 1
    funext c
    refine propext (exists_congr fun a => and_congr_right fun _ => ?_)
    simp only [OrdinaryData.comparison, S18.comparisonOf, mem_singleton_iff, forall_eq]
    exact h3 a

end CriticalFK.P570

#print axioms CriticalFK.P570.OrdinaryStandardTransfer_of
