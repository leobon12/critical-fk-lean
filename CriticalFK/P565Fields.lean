import CriticalFK.P565Pullback
import CriticalFK.P513Sphere
import CriticalFK.I01StatementsActual9

/-! P565: extension of the ordinary experiment by the fixed companion kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical ZeroAtInfty
namespace CriticalFK.P565
open I01

theorem map_compProd_comap {A B C : Type} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (μ : Measure A) [SFinite μ]
    (K : Kernel B C) [IsSFiniteKernel K] (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ K.comap f hf).map (Prod.map f id) = μ.map f ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs,
    Measure.compProd_apply ((hf.prodMap measurable_id) hs), Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

theorem marked_fst_ac :
    S09.sphereMarkedLaw.map Prod.fst ≪ S09.sphereSamplingLaw := by
  apply Measure.AbsolutelyContinuous.mk
  intro s hs h0
  rw [Measure.map_apply measurable_fst hs]
  exact measure_eq_zero_iff_ae_notMem.2
    (P192.marked_of_sample (measure_eq_zero_iff_ae_notMem.1 h0))

/-- Palm marking, restriction to separated ends, and the height coordinate
preserve absolute continuity of the underlying normalized sphere and loops. -/
theorem ordinary_target_ac {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (hl : Measurable x.limit) (hh : Measurable x.height)
    (ha : x.law.map (fun ω => (x.limit ω, x.height ω)) ≪ ordinaryContinuumClass)
    (hN : S09.sphereSamplingLaw.map P513.normalized =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)) :
    x.law.map (ordinaryFieldTarget x) ≪
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection) := by
  have hclass : ordinaryContinuumClass.map Prod.fst =
      S09.sphereMarkedLaw.restrict {z | OrdinaryEnds z} := by
    unfold ordinaryContinuumClass
    simp
  have h1 : x.law.map x.limit ≪ S09.sphereMarkedLaw := by
    have h := ha.map measurable_fst
    rw [Measure.map_map measurable_fst (hl.prodMk hh), hclass] at h
    exact h.trans Measure.absolutelyContinuous_restrict
  have h2 := (h1.map measurable_fst).trans marked_fst_ac
  have h3 := h2.map P513.measurable_normalized
  rw [Measure.map_map measurable_fst hl,
    Measure.map_map P513.measurable_normalized (measurable_fst.comp hl), hN] at h3
  exact h3

/-- Enumeration is a Borel relation, including non-enumerable junk wall lists.
Its first clause is membership in the Borel range of the sequence coding. -/
theorem measurableSet_enumerates :
    MeasurableSet {q : S10.WallSystem × ST3.LoopCollection | S10.Enumerates q.1 q.2} := by
  let : MeasurableSpace P203.LoopPoint := borel P203.LoopPoint
  let : BorelSpace P203.LoopPoint := ⟨rfl⟩
  let : MeasurableSpace P203.LoopSequence := borel P203.LoopSequence
  let : BorelSpace P203.LoopSequence := ⟨rfl⟩
  let := ST3.collection_polish
  have hR : MeasurableSet {S : S10.WallSystem | ∃ Γ, S10.Enumerates S Γ} := by
    have he : {S : S10.WallSystem | ∃ Γ, S10.Enumerates S Γ} =
        P203.wallPoints ⁻¹' Set.range P203.sequenceValues := by
      ext S
      exact P203.enumerates_iff_sequence S
    rw [he]
    exact P203.sequenceValues_embedding.measurableSet_range.preimage P203.measurable_wallPoints
  have he : {q : S10.WallSystem × ST3.LoopCollection | S10.Enumerates q.1 q.2} =
      {q | (∃ Γ, S10.Enumerates q.1 Γ) ∧ S10.unmarked q.1 = q.2} := by
    ext q
    constructor
    · intro h
      exact ⟨⟨q.2, h⟩, P203.unmarked_eq_of_enumerates h⟩
    · rintro ⟨h, he⟩
      change S10.Enumerates q.1 q.2
      rw [← he]
      exact Classical.epsilon_spec h
  rw [he]
  exact (hR.preimage measurable_fst).inter
    (measurableSet_eq_fun (P203.measurable_unmarked.comp measurable_fst) measurable_snd)

theorem companion_support (hC : I01.FieldCompanionExtension)
    (hU : S10.U6_1b) :
    ∀ᵐ z ∂((ST2.Pcrit : Measure ST2.State).prod
      (ST3.cle4Law : Measure ST3.LoopCollection)) ⊗ₘ fieldCompanionKernel,
      S10.Enumerates z.2.2 z.1.2 := by
  have hP := (hU false).1
  have := hP.1
  rw [hC.2]
  have hm : Measurable (fun z : ST2.State × S10.WallSample =>
      ((z.1, S10.unmarked z.2.2), z.2)) :=
    (measurable_fst.prodMk (P203.measurable_unmarked.comp measurable_snd.snd)).prodMk measurable_snd
  apply (ae_map_iff hm.aemeasurable (measurableSet_enumerates.preimage
    (measurable_snd.snd.prodMk measurable_fst.snd))).2
  exact Measure.quasiMeasurePreserving_snd.ae (hP.2.2.1.mono fun _ h => h.2)

/-- The colours do not change the loops of the walls. -/
theorem paint_enumerates {f : ST1.Sphere ≃ₜ ST1.Sphere} {s : S09.SphereMarked} {w : S10.WallSample} {Γ : ST3.LoopCollection}
    (h : S10.Enumerates w.2 Γ) : S10.Enumerates (paintSample f s w).2 Γ := by
  unfold paintSample
  split_ifs
  · exact h
  · intro L
    rw [h L]
    congr 1
    ext n
    cases hn : w.2 n <;> simp [flipSample, S10.selectedWall, hn]

/-- Core extension theorem with the intrinsic normalization identity exposed. -/
theorem field_extension_of_reference (hC : I01.FieldCompanionExtension)
    (hU : S10.U6_1b)
    (hN : S09.sphereSamplingLaw.map P513.normalized =
      (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)) :
    I01.OrdinaryFieldExtension_repaired := by
  intro Ω _ x hx
  have := hx.2.1
  have := hC.1
  have hl := hx.2.2.2.1
  have hh := hx.2.2.2.2.1
  have ht := P513.measurable_ordinaryFieldTarget x hl
  have he := P513.fieldLaw_eq x hl
  have hm : (ordinaryFieldLaw x).map Prod.fst = x.law := by
    rw [he]
    exact Measure.fst_compProd _ _
  refine ⟨ht, hm, extraction_pullback x hx (ordinaryFieldLaw x) Prod.fst
    ⟨measurable_fst, hm⟩, ?_⟩
  have ha := ordinary_target_ac x hl hh hx.2.2.2.2.2.1 hN
  have hs := Measure.ae_ae_of_ae_compProd ((ha.compProd_left fieldCompanionKernel).ae_le (companion_support hC hU))
  -- given the target the plain walls enumerate the loops, and the colours do not change the loops
  have hsp : ∀ᵐ s ∂x.law ⊗ₘ fieldCompanionKernel.comap (ordinaryFieldTarget x) ht,
      S10.Enumerates s.2.2 (ordinaryFieldTarget x s.1).2 := by
    have hR : MeasurableSet {s : OrdinaryFieldSample Ω | S10.Enumerates s.2.2 (ordinaryFieldTarget x s.1).2} :=
      measurableSet_enumerates.preimage (measurable_snd.snd.prodMk (ht.comp measurable_fst).snd)
    exact (Measure.ae_compProd_iff hR).2 (ae_of_ae_map ht.aemeasurable hs)
  have hb : plainOrdinaryFieldLaw x = x.law ⊗ₘ fieldCompanionKernel.comap (ordinaryFieldTarget x) ht :=
    P513.bind_eq_compProd _ (fieldCompanionKernel.comap (ordinaryFieldTarget x) ht)
  rw [ordinaryFieldLaw, hb]
  have hcol : Measurable fun s : OrdinaryFieldSample Ω =>
      (s.1,paintSample (S16.prescribedNormalization (x.limit s.1).1.2) (x.limit s.1) s.2) := by
    have := (P589.Colours.paintSample_measurable .marks).comp
      (f := fun s : OrdinaryFieldSample Ω => (x.limit s.1,s.2)) ((hl.comp measurable_fst).prodMk measurable_snd)
    simp only [Function.comp_def, P705.gaugeMap_marks] at this
    exact measurable_fst.prodMk this
  refine (ae_map_iff hcol.aemeasurable
    (measurableSet_enumerates.preimage (measurable_snd.snd.prodMk (ht.comp measurable_fst).snd))).2 ?_
  filter_upwards [hsp] with s hs
  exact paint_enumerates hs

/-- Goal 1, using the earlier named input which proves the required intrinsic
normalization identity. -/
theorem OrdinaryFieldExtension_repaired_of
    (hN : S02.CLE4SphereLaw) (hU : S10.U6_1b) : I01.OrdinaryFieldExtension_repaired :=
  field_extension_of_reference (P513.FieldCompanionExtension_of hN hU) hU
    (P513.normalized_law hN)

end CriticalFK.P565

#print axioms CriticalFK.P565.ordinary_target_ac
#print axioms CriticalFK.P565.measurableSet_enumerates
#print axioms CriticalFK.P565.companion_support
#print axioms CriticalFK.P565.OrdinaryFieldExtension_repaired_of
