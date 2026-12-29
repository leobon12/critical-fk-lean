import CriticalFK.P979PlanDefs
import CriticalFK.P979Raw

/-! Independent obligations remaining in the lifting of the raw field law. -/
noncomputable section
open Set Filter MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P979
open S07 P931

/-- Construct measurable versions on CutSample from
`(P474.cuttingLaw h hz).1.1`, the a.e. measurable actual branch reader.
Read the least matching offspring index, its actual disk and the labels;
P979.selected_raw_tuple proves injectivity and the raw field identities.
Use P474.TameSamples.cutRegions and ComponentSamples.pullAux_meas for the
auxiliary fields, and note that pinchChild preserves chart and positive.
No field factorization is needed. -/
def Gap1 : Prop := GeometricSelection

/-- Integrate the fixed-mark raw law over S05.J 2 z, keeping the disk.
For each disk use the measurable section of B, apply RawNegativeLaw to
Finset.univ.image k.val, and reindex its finite product by k's equivalence
with that image (Measure.pi_map_piCongrLeft).
Use P474.ae_marked, Fubini, and the supplied joint a.e. measurability to
integrate measurable versions. No selection or P5_3 is used. -/
def Gap2 : Prop := MarkedRawLaw

theorem Gap2_plan (h1 : Gap1) (h2 : Gap2) : P931.Gap2 := by
  intro ht h hr z hz c ι _ m pick lab hp hl hi hu A hA hn
  obtain ⟨R⟩ := h1 ht h z hz c ι m pick lab hp hl hi hu A hA hn
  have := P474.signed_prob hz c
  have := fields_prob c ι
  have : IsFiniteMeasure (P474.forkInput z c A) := inferInstanceAs
    (IsFiniteMeasure ((signedInputLaw z c).restrict (P474.inputPath c ⁻¹' A)))
  refine ⟨R.seed_meas, ?_⟩
  apply selection_partition (P474.forkInput z c A) (fieldsLaw c ι)
    R.seed_meas (measurable_sample ht c) R.base_meas R.index_meas R.base_eq
  intro k
  let C : Set CutSample := R.index ⁻¹' {k}
  let B : Set CutSample := R.event ∩ C
  let σ := (P474.forkInput z c A).restrict ((R.index ∘ S44.signedSample c) ⁻¹' {k})
  have hC : MeasurableSet C := R.index_meas (measurableSet_singleton k)
  have hB : MeasurableSet B := R.event_meas.inter hC
  have hσ : σ = geometryInput z c B := by
    change (P474.forkInput z c A).restrict (S44.signedSample c ⁻¹' C) =
      geometryInput z c (R.event ∩ C)
    rw [R.input_eq]
    unfold geometryInput
    rw [Measure.restrict_restrict ((measurable_sample ht c) hC)]
    congr 1
    ext w
    simp only [mem_inter_iff, mem_preimage]
    exact and_comm
  have he : ∀ᵐ w ∂σ, (forkSeed c pick lab w).2 = tupleFields c k w := by
    filter_upwards [ae_restrict_of_ae R.fields_eq,
      ae_restrict_mem ((R.index_meas.comp (measurable_sample ht c))
        (measurableSet_singleton k))] with w hw hk
    change R.index (S44.signedSample c w) = k at hk
    simpa only [hk] using hw
  have hneg : ∀ᵐ w ∂σ, tupleNegative c k w := by
    filter_upwards [ae_restrict_of_ae R.negative,
      ae_restrict_mem ((R.index_meas.comp (measurable_sample ht c))
        (measurableSet_singleton k))] with w hw hk
    change R.index (S44.signedSample c w) = k at hk
    simpa only [hk] using hw
  have hm : AEMeasurable (fun w => (S44.signedSample c w, tupleFields c k w)) σ :=
    (measurable_sample ht c).aemeasurable.prodMk
      ((R.seed_meas.snd.mono_measure Measure.restrict_le_self).congr he)
  have hraw := h2 ht hr z hz c ι k B hB (hσ ▸ hm) (hσ ▸ hneg)
  change σ.map (fun w => (S44.signedSample c w, (forkSeed c pick lab w).2)) =
    (σ.map (S44.signedSample c)).prod (fieldsLaw c ι)
  calc
    σ.map (fun w => (S44.signedSample c w, (forkSeed c pick lab w).2)) =
        σ.map (fun w => (S44.signedSample c w, tupleFields c k w)) :=
      Measure.map_congr (he.mono fun w hw => Prod.ext rfl hw)
    _ = _ := by rw [hσ]; exact hraw

end CriticalFK.P979
