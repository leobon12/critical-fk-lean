import CriticalFK.P1103Defs

/-! A plane-supported collection is recovered from its countable disk
restrictions. Compatible local marginals determine the full sequence law. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P1103
open S10 P1023

def loopCoordinates (Γ : ST3.LoopCollection) : ℕ → ST3.LoopCollection :=
  fun n => diskPart n Γ

theorem measurable_loopCoordinates : Measurable loopCoordinates :=
  measurable_pi_iff.mpr measurable_diskPart

theorem loopCoordinates_compatible (Γ : ST3.LoopCollection) :
    CompatibleLoops (loopCoordinates Γ) :=
  fun _ _ h => diskPart_part h Γ

abbrev PlaneCollection := {Γ : ST3.LoopCollection // P38.PlaneSupported Γ}

instance : Nonempty PlaneCollection :=
  ⟨⟨ST3.emptyCollection, fun _ h => (h rfl).elim⟩⟩

theorem planeCollection_standardBorel : StandardBorelSpace PlaneCollection := by
  let := ST3.collection_polish
  exact P38.measurableSet_planeSupported.standardBorel

def planeCoordinates (Γ : PlaneCollection) : ℕ → ST3.LoopCollection :=
  loopCoordinates Γ.val

theorem planeCoordinates_injective : Function.Injective planeCoordinates := by
  intro Γ Δ he
  apply Subtype.ext
  have hΓ : Tendsto (planeCoordinates Γ) atTop (𝓝 Γ.val) :=
    P38.localCollection_tendsto Γ.property
  have hΔ : Tendsto (planeCoordinates Δ) atTop (𝓝 Δ.val) :=
    P38.localCollection_tendsto Δ.property
  rw [he] at hΓ
  exact tendsto_nhds_unique hΓ hΔ

theorem planeCoordinates_embedding : MeasurableEmbedding planeCoordinates := by
  let := ST3.collection_polish
  let := planeCollection_standardBorel
  exact (measurable_loopCoordinates.comp measurable_subtype_coe).measurableEmbedding
    planeCoordinates_injective

def collectionDecode (L : ℕ → ST3.LoopCollection) : ST3.LoopCollection :=
  (planeCoordinates_embedding.invFun L).val

theorem measurable_collectionDecode : Measurable collectionDecode :=
  measurable_subtype_coe.comp planeCoordinates_embedding.measurable_invFun

theorem collectionDecode_planeSupported (L : ℕ → ST3.LoopCollection) :
    P38.PlaneSupported (collectionDecode L) :=
  (planeCoordinates_embedding.invFun L).property

theorem collectionDecode_coordinates {Γ : ST3.LoopCollection}
    (hΓ : P38.PlaneSupported Γ) : collectionDecode (loopCoordinates Γ) = Γ :=
  congrArg Subtype.val (planeCoordinates_embedding.leftInverse_invFun ⟨Γ, hΓ⟩)

theorem coordinates_collectionDecode {L : ℕ → ST3.LoopCollection}
    (hL : L ∈ range planeCoordinates) : loopCoordinates (collectionDecode L) = L := by
  obtain ⟨Γ, rfl⟩ := hL
  exact congrArg planeCoordinates (planeCoordinates_embedding.leftInverse_invFun Γ)

theorem measurableSet_compatibleLoops :
    MeasurableSet {L : ℕ → ST3.LoopCollection | CompatibleLoops L} := by
  let := ST3.collection_polish
  simp only [CompatibleLoops, Set.ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => ?_
  by_cases h : n ≤ m
  · have he : MeasurableSet {L : ℕ → ST3.LoopCollection |
        diskPart n (L m) = L n} := measurableSet_eq_fun
          ((measurable_diskPart n).comp (measurable_pi_apply m)) (measurable_pi_apply n)
    simpa [h] using he
  · simp [h]

theorem localLoopLaws_sequence {ν : ProbabilityMeasure ST3.LoopCollection}
    {P : Measure LocalSamples} [IsProbabilityMeasure P]
    (hl : LocalLoopLaws ν P) (hc : ∀ᵐ x ∂P, CompatibleLoops (localLoops x)) :
    P.map localLoops = (ν : Measure ST3.LoopCollection).map loopCoordinates := by
  apply Lib.N21_2.compatible_sequence_unique (r := fun n _ Γ => diskPart n Γ)
  · intro n m _
    exact measurable_diskPart n
  · exact (ae_map_iff measurable_localLoops.aemeasurable
      measurableSet_compatibleLoops).mpr hc
  · exact (ae_map_iff measurable_loopCoordinates.aemeasurable
      measurableSet_compatibleLoops).mpr (ae_of_all _ loopCoordinates_compatible)
  · intro n
    rw [Measure.map_map (measurable_pi_apply n) measurable_localLoops,
      Measure.map_map (measurable_pi_apply n) measurable_loopCoordinates]
    exact hl n

theorem glue_local_loops (ν : ProbabilityMeasure ST3.LoopCollection)
    (P : Measure LocalSamples) [IsProbabilityMeasure P]
    (hp : ∀ᵐ Γ ∂(ν : Measure ST3.LoopCollection), P38.PlaneSupported Γ)
    (hl : LocalLoopLaws ν P) (hc : ∀ᵐ x ∂P, CompatibleLoops (localLoops x)) :
    ∃ G : LocalSamples → ST3.LoopCollection, Measurable G ∧
      P.map G = (ν : Measure ST3.LoopCollection) ∧
      ∀ᵐ x ∂P, P38.PlaneSupported (G x) ∧
        ∀ n, diskPart n (G x) = localLoops x n := by
  have he := localLoopLaws_sequence hl hc
  have hr : ∀ᵐ L ∂(ν : Measure ST3.LoopCollection).map loopCoordinates,
      L ∈ range planeCoordinates :=
    (ae_map_iff measurable_loopCoordinates.aemeasurable
      planeCoordinates_embedding.measurableSet_range).mpr
        (hp.mono fun Γ hΓ => ⟨⟨Γ, hΓ⟩, rfl⟩)
  rw [← he] at hr
  refine ⟨collectionDecode ∘ localLoops,
    measurable_collectionDecode.comp measurable_localLoops, ?_, ?_⟩
  · rw [← Measure.map_map measurable_collectionDecode measurable_localLoops, he,
      Measure.map_map measurable_collectionDecode measurable_loopCoordinates]
    have hd : collectionDecode ∘ loopCoordinates =ᵐ[(ν : Measure ST3.LoopCollection)] id :=
      hp.mono fun Γ hΓ => collectionDecode_coordinates hΓ
    rw [Measure.map_congr hd, Measure.map_id]
  · filter_upwards [ae_of_ae_map measurable_localLoops.aemeasurable hr] with x hx
    exact ⟨collectionDecode_planeSupported _,
      fun n => congrFun (coordinates_collectionDecode hx) n⟩

#print axioms glue_local_loops

end CriticalFK.P1103
