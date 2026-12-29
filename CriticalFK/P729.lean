import CriticalFK.P468Plan
import CriticalFK.P729Lines
import CriticalFK.P729Samples

/-! P468.Gap3: the alternating cutting tree exists on almost every signed sample.
For EVERY fixed quantum field almost every coupled pair is good. The good triples contain a Borel set,
whose projection is null measurable for the law of `duoOf`; Fubini is then used on signed samples (P729Samples). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped Classical ENNReal NNReal
namespace CriticalFK.P729
open S44 P25 P468 IGBlueprint.Lib
open InteractingSLE.Sec7.Lemma725RefFull (dilField)

/-- A Borel set of good triples, of full measure over EVERY quantum field. -/
theorem good_triples : ∃ (Q : Measure (Om × HField)) (B : Set (HField × (Om × HField))),
    IsProbabilityMeasure Q ∧ Q.map Prod.snd = zeroLaw ∧ MeasurableSet B ∧
    (∀ p ∈ B, TreeData (p.1, p.2.2) p.2.1) ∧ ∀ φ, ∀ᵐ q ∂Q, (φ, q) ∈ B := by
  obtain ⟨K, hK, hc, hs, hm⟩ := loop_coupling
  have hP := cuttingTree_ok.prob
  have hfst : (cuttingTree.P ⊗ₘ K).map Prod.fst = cuttingTree.P := Measure.fst_compProd _ K
  have up : ∀ {R : Om → Prop}, (∀ᵐ ω ∂cuttingTree.P, R ω) → ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, R q.1 :=
    fun h => ae_of_ae_map measurable_fst.aemeasurable (hfst.symm ▸ h)
  have hr : ∀ᵐ q ∂cuttingTree.P ⊗ₘ K, LoopMatch q.1 q.2 ∧ TreeGeometry q.1 ∧ TreePockets q.1 ∧
      TreeNoTouch q.1 ∧ volume (H \ cuttingTree.rg beadInterior q.1) = 0 := by
    filter_upwards [hm, up ae_treeGeometry, up ae_treePockets,
      up (ae_standard_subtree_no_touch loopCoord_conf P201.bd_dWin loop_twoValued),
      up ae_old_regions_full] with q h1 h2 h3 h4 h5 using ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨S, h0, mS, hS⟩ := hr.exists_measurable_mem
  refine ⟨cuttingTree.P ⊗ₘ K, (Prod.snd ⁻¹' S) ∩ {p | TreeLines p.1 p.2.2 p.2.1},
    inferInstance, hs, (measurable_snd mS).inter measurable_lines, ?_, fun φ => ?_⟩
  · rintro p ⟨h, hl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS _ h
    exact ⟨h1, h2, h3, h4, hl, h5⟩
  · filter_upwards [h0, ae_treeLines K hc φ] with q h1 h2 using ⟨h1, h2⟩

/-- **Gap3 of P468.** -/
theorem Gap3_of (hT : CriticalFK.S44.Q13_transport) (hL : CriticalFK.S44.Q14_link) :
    CriticalFK.P468.Gap3 := by
  intro c l hl
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨Q, B, hQ, hs, mB, hB, hf⟩ := good_triples
  have hz : (l * u, l * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hl hu.1, mul_pos hl (sub_pos.2 hu.2)⟩
  filter_upwards [witness_samples hT hL hz hs mB hf] with w hw
  obtain ⟨ω, hω⟩ := hw
  exact ⟨ω, hB _ hω⟩

end CriticalFK.P729
#print axioms CriticalFK.P729.Gap3_of
