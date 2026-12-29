import CriticalFK.P1816Chance
import CriticalFK.P1758Assemble
import CriticalFK.P1758Moved
import CriticalFK.P1758Few
import CriticalFK.P1817Law2
import CriticalFK.P1817Fair
import CriticalFK.P1818

/-! P1817: the repaired clause `P1816.MixedPair` gives the pools for the central loop (`P1602.RootPools`) for every
surface which has it: the repair of `P1758.Gap1` and `P1758.Gap2` is enough for `P1602.Gap1`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1817
open CriticalFK.I01 CriticalFK.P701 CriticalFK.P1602 CriticalFK.P1761 CriticalFK.S15 CriticalFK.P1758
open S10 (WallSample ValidSystem unmarked)
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}

theorem chances_one_at (H : WallInputs) (hB : FairAt x) {R : Reader} (hR : Measurable R)
    {Λ : Fld protoWindow × Loop → ℝ} (hΛ : Measurable Λ) {g : Shape} {ℓ : ST2.State × Loop → ℝ} (hℓ : Measurable ℓ)
    {Z : Place → ℝ≥0∞} (hZ : Measurable Z) (h : ChanceOf x g ℓ Z) (hx : IsSurface .free x)
    (hG : ∀ᵐ r ∂sampleLaw x, Fair R Λ g ℓ r) : ∃ Z', IsChances x g (loopAt R) (lengthAt R Λ) Z' := by
  have hC := H.cle
  have h6 := H.six.1
  have hh := H.six.2.1
  have hK : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of hC h6).1
  have := placeLaw_prob hx
  have := law_prob hx
  have := (Measure.isProbabilityMeasure_map_iff (μ := x.primary.law) (centred_measurable hx).aemeasurable).2 inferInstance
  have ip : IsProbabilityMeasure (sampleLaw x) := by unfold sampleLaw; infer_instance
  let ν := (sampleLaw x).map fieldsOf
  have iν : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff fieldsOf_measurable.aemeasurable).2 ip
  have hZ' : Measurable fun r : Place × WallSample => Z r.1 := hZ.comp measurable_fst
  let μ := ((sampleLaw x).withDensity fun r => Z r.1).map fieldsOf
  have hμ : μ ≪ ν := (withDensity_absolutelyContinuous _ _).map fieldsOf_measurable
  have hs : SFinite μ := by
    have : SFinite ((sampleLaw x).withDensity fun r => Z r.1) := inferInstance
    exact inferInstance
  have hfull : ∀ᵐ t ∂fullLaw x, Fair R Λ g ℓ (dropLoop t) := by
    rw [← full_drop hC h6 hx] at hG
    exact ae_of_ae_map dropLoop_measurable.aemeasurable hG
  have hcount : ∀ᵐ t ∂fullLaw x, t.1 ∈ Counted := P599.ae_fst_compProd _ _ (centre_counted hx)
  have hf := loopAt_measurable hh hR
  have hm := lengthAt_measurable hh hR hΛ
  refine ⟨μ.rnDeriv ν, hf, hm, Measure.measurable_rnDeriv _ _, fun p hp => ?_, ?_, fun p hp => ?_, fun p hp j A hA => ?_⟩
  · exact view_ae_at hC h6 hB hx (hfull.mono fun t ht => listed_of ht hp)
  · exact view_ae_at hC h6 hB hx (hfull.mono fun t ht => nice_of ht)
  · refine view_ae_at hC h6 hB hx ?_
    filter_upwards [hfull, hcount] with t ht hc hl
    exact all_of ht hp hc hl
  · have hE : MeasurableSet (Prod.fst ⁻¹' A ∩ {u | Is (loopAt R) (lengthAt R Λ) p u j}) :=
      (measurable_fst hA).inter (is_measurable hf hm p j)
    have hφ : Measurable fun F => mass g (label p) (lengthAt R Λ (near p F)) j := by
      have h1 : Measurable fun F => lengthAt R Λ (near p F) j := (hm j).comp (near_measurable p)
      exact Measurable.ite (measurableSet_lt measurable_const h1)
        ((weight_measurable g).comp (h1.div_const _)).ennreal_ofReal measurable_const
    have hφA := hφ.indicator hA
    have hw := loopWeight_measurable g hℓ
    rw [view_fields_at hC h6 hB hx, view_full_at hC h6 hB hx, Measure.map_apply viewOf_measurable hE,
      full_apply hC h6 hℓ hZ h hx (viewOf_measurable hE)]
    calc _ = ∫⁻ r, Z r.1 * A.indicator (fun F => mass g (label p) (lengthAt R Λ (near p F)) j) (fieldsOf r) ∂sampleLaw x := by
          refine lintegral_congr_ae (hG.mono fun r hr => ?_)
          refine congrArg (Z r.1 * ·) (one_loop hr hp j A (fun l => Iff.rfl) ?_)
          exact ((hw.comp measurable_fst).indicator (viewOf_measurable hE)).comp (by fun_prop)
      _ = ∫⁻ F, A.indicator (fun F => mass g (label p) (lengthAt R Λ (near p F)) j) F ∂μ := by
          rw [lintegral_map hφA fieldsOf_measurable]
          exact (lintegral_withDensity_eq_lintegral_mul _ hZ' (hφA.comp fieldsOf_measurable)).symm
      _ = ∫⁻ F, μ.rnDeriv ν F * A.indicator (fun F => mass g (label p) (lengthAt R Λ (near p F)) j) F ∂ν := by
          conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν hμ]
          exact lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hφA
      _ = _ := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun F => ?_
          by_cases hF : F ∈ A <;> simp [indicator, hF]

/-- **The pools of `P1602.RootPools` for every surface whose input law has the clause `P1816.MixedPair`**, from named steps alone. -/
theorem rootPools_at (H : WallInputs) (M : MapInputs) (h9 : S08.P5_9) (hx : IsSurface .free x) (hP : P1816.MixedPair (I01.inputLaw x)) :
    ∃ ρ₀ ρ, IsRootPools x ρ₀ ρ := by
  have hB : FairAt x := FairColour_of h9 Ω x hx hP
  have hD := movedWalls_of H M
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of H.cle H.six.1)
  obtain ⟨ℓ, hℓ, hpos⟩ := exists_length (P189.length_core h9.1 P192.intrinsic_version_closed)
  obtain ⟨Λ, hΛ, hΛ'⟩ := P1818.Gap3_of H.cle h9
  obtain ⟨R, hR, hR'⟩ := good_reader H.six.1 H.six.2.1 protoWindow
  obtain ⟨g, Z, hZ, hc⟩ := P1816.CentralChance_of ℓ hℓ Ω x hx hP
  have hK : IsMarkovKernel fieldCompanionKernel := (P513.FieldCompanionExtension_of H.cle H.six.1).1
  have := placeLaw_prob hx
  have hS : placeLaw x ≪ sphereLoops.prod (gaussianReal 0 1) := (target_law H.cle hx).2.1
  have hT : ∀ᵐ X ∂placeLaw x, Single X.1.2 ∧ (∀ i : Occurrence X.1.2, 0 < ℓ (X.1.1,occurrenceLoop i)) ∧
      ∀ ε : ℝ, 0 < ε → {i : Occurrence X.1.2 | ε < ℓ (X.1.1,occurrenceLoop i)}.Finite :=
    hS.ae_le (Measure.quasiMeasurePreserving_fst.ae ((single_ae H.cle H.six.1).and (hpos.and (fewLong_of h9 ℓ hℓ))))
  obtain ⟨Z', h⟩ := chances_one_at H hB hR hΛ hℓ.borel hZ hc hx (by
    filter_upwards [right_ae H hD hR' (hΛ' ℓ hℓ) hS, P599.ae_fst_compProd _ addedKernel hT,
      P599.ae_fst_compProd _ addedKernel (total_ae hℓ.borel hZ hc hx)] with r h1 h2 h3
    exact ⟨h1.2, hℓ.borel, h2.1, h2.2.1, h2.2.2, h3⟩)
  have := viewLaw_prob hF hx
  refine ⟨protoPool g _ _, shellPool g _ _, proto_markov h, ?_, ⟨listLength g _, fun p => _,
    listLength_measurable h.lengths, fun j => (h.loops j).comp measurable_fst, proto_listed h⟩, fun s hs hf => ⟨shell_markov h s, ?_⟩,
    Good g _ _, good_ae h, fun s hs hf c i hi u hu u' hu' ha => shell_moved h hs hf c i hi hu hu' ha⟩
  · rw [← viewLaw_fst]; exact proto_free h
  · rw [← viewLaw_fst]; exact shell_free h hs hf

end CriticalFK.P1817
#print axioms CriticalFK.P1817.rootPools_at
