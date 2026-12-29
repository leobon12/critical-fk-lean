import CriticalFK.P1637Plan
import CriticalFK.P1854Tree
import CriticalFK.K13Tests

/-! P2062: `P1637.bare_of` for ONE given placement of the pair and ONE embedding kernel. New: the input law is a function of the pair of
fans and the kernel only, and the placement is the given one up to a homeomorphism for each sample. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2062
open I01 S48 P1637

variable {Ω Z Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] [MeasurableSpace Y]
  [StandardBorelSpace Y] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- **The extraction before its marks are placed**, for the placement data `R`; `Q` is any property of its samples. -/
theorem bare_with (hF : I01.FiniteFanRealization) (hM : S48.FanMesh) (hm : MosaicLimitsExist) (h3 : TreeDetermines) (h4 : SpatialFromPlaced)
    (h : IsFan Φ) (h0 : Φ.start = none) {K : Kernel (Core Z) EmbeddedPart} (hK : IsEmbedding Φ K) (hE : K13.HasExploration (K13.builtLaw Φ K))
    (hX : P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd)) {R : P661.Raw Z Y} (hp : IsProbabilityMeasure R.law)
    (hs : ∀ j, 0 < R.scale j) (hsl : Tendsto R.scale atTop atTop)
    (hx' : ∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = pairLaw (R.scale j)) (hq : Measurable R.q) (hl : R.law.map R.q = coreLaw Φ)
    (hy : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Welded Φ (R.q y).2 (R.e y) ∧ P661.Placed Φ R y)
    (hgeom : PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H)
    {Q : (x : ℕ → PalmSample) → Core Z → (∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere) → Prop}
    (hQ : ∀ᵐ y ∂(R.law), Q (fun j => R.x j y) (R.q y) (R.H y)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (_ : StandardBorelSpace Ω') (x : RawSurfaceData Ω'), Bare x ∧ x.primary.scale = R.scale ∧
      (EvenRed (x.primary.law.map (surfaceInput x)) ∧ P1816.MixedPair (x.primary.law.map (surfaceInput x))) ∧
      x.primary.law.map (surfaceInput x) = (coreLaw Φ ⊗ₘ K).map (fun w => (coreTree Φ w.1,w.2)) ∧
      ∃ q : Ω' → Core Z, Measurable q ∧ x.primary.law.map q = coreLaw Φ ∧ ∀ᵐ s ∂x.primary.law, ∃ H, Q (fun j => x.primary.finite j s) (q s) H ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ j p, x.primary.placement s j p = g (H j p) := by
  have iK := hK.markov
  have hy' : ∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ P661.Placed Φ R y := hy.mono fun y a => ⟨a.1, a.2.2⟩
  obtain ⟨ht, htree⟩ := tree_facts hF h h0 hs hsl (fun j => (hx' j).1) hq hl hy'
  have hext := P661.extraction_of hF hM P661.fanNodes h h0 hp hs hsl hx' hq hl hy' hgeom
  -- the law of the pair with the new sphere
  let μ := R.law
  let L : Kernel Y EmbeddedPart := K.comap R.q hq
  have hne : Nonempty (Y × EmbeddedPart) := by
    obtain ⟨y⟩ : Nonempty Y := nonempty_of_isProbabilityMeasure R.law
    obtain ⟨E⟩ : Nonempty EmbeddedPart := nonempty_of_isProbabilityMeasure (K (R.q y))
    exact ⟨(y,E)⟩
  let ν := twin μ L ht
  have hfst : MeasurePreserving Prod.fst ν μ := ⟨measurable_fst, twin_fst μ L ht⟩
  have hsnd : MeasurePreserving Prod.snd ν (μ ⊗ₘ L) := ⟨measurable_snd, twin_snd μ L ht⟩
  have hpair : (μ ⊗ₘ L).map (fun w => (R.q w.1,w.2)) = coreLaw Φ ⊗ₘ K := by
    rw [P599.map_compProd_pull μ L K hq.aemeasurable (ae_of_all _ fun _ => rfl), hl]
  have mpair : Measurable fun w : Y × EmbeddedPart => (R.q w.1,w.2) := (hq.comp measurable_fst).prodMk measurable_snd
  have hglued' : ∀ᵐ s ∂ν, Glued Φ (R.q s.2.1) s.2.2 := by
    have a1 := hK.glued
    rw [← hpair] at a1
    exact hsnd.quasiMeasurePreserving.ae (ae_of_ae_map mpair.aemeasurable a1)
  have htree1 : ∀ᵐ s ∂ν, R.tree Φ s.1 = coreTree Φ (R.q s.1) := hfst.quasiMeasurePreserving.ae htree
  have hsf : MeasurePreserving (fun s : Y × (Y × EmbeddedPart) => s.2.1) ν μ :=
    ⟨measurable_snd.fst, by
      have a1 : (ν.map Prod.snd).map Prod.fst = μ := by rw [hsnd.map_eq]; exact Measure.fst_compProd μ L
      rwa [Measure.map_map measurable_fst measurable_snd] at a1⟩
  have htree2 : ∀ᵐ s ∂ν, R.tree Φ s.2.1 = coreTree Φ (R.q s.2.1) := hsf.quasiMeasurePreserving.ae htree
  have hsame : ∀ᵐ s ∂ν, coreTree Φ (R.q s.1) = coreTree Φ (R.q s.2.1) := by
    filter_upwards [twin_same μ L ht, htree1, htree2] with s a1 a2 a3
    rw [← a2, ← a3, a1]
  have hl1 : ν.map (fun s => R.q s.1) = coreLaw Φ := (P599.map_pull hfst hq.aemeasurable).trans hl
  have hl2 : ν.map (fun s => R.q s.2.1) = coreLaw Φ := (P599.map_pull hsf hq.aemeasurable).trans hl
  have hglued : ∀ᵐ s ∂ν, Glued Φ (R.q s.1) s.2.2 := by
    filter_upwards [h3 Ω Z T Φ h h0 _ ν _ _ (hq.comp measurable_fst) (hq.comp measurable_snd.fst) hl1 hl2 hsame, hglued'] with s a1 a2
      using a1 _ a2
  have hgood : ∀ᵐ s ∂ν, ∀ side, P660.GoodFan Φ ((R.q s.1).2.2 side) :=
    hfst.quasiMeasurePreserving.ae (both_sides h hq hl (P660.goodFan_ae h))
  have hy1 : ∀ᵐ s ∂ν, 0 < (R.q s.1).2.1 ∧ Welded Φ (R.q s.1).2 (R.e s.1) ∧ P661.Placed Φ R s.1 :=
    hfst.quasiMeasurePreserving.ae hy
  have hpick : ∀ᵐ s ∂ν, Choice Φ R s (pick Φ R s) := by
    filter_upwards [hglued, hgood, hy1] with s ⟨e, a1, a2, a3⟩ a4 a5
    obtain ⟨H, hH⟩ := weld_homeo h0 (fun side => (a4 side).1) a5.2.1 a1
    exact pick_spec Φ R ⟨(e,H), a1, a2, a3, hH⟩
  let x := bareData Φ R ν
  have hEx : embeddedPart x =ᵐ[ν] fun s => s.2.2 := by
    filter_upwards [hgood, hpick] with s a1 a2 using embedded_eq (fun side => (a1 side).2.2) a2
  have hxlaw : x.primary.law = ν := rfl
  -- the clauses
  have hprim : IsPrimaryExtraction x.primary :=
    primary_shift (P599.pull_primary (R.data Φ) hfst (past_le ht) (sources_measurable h hq) ⟨hext, hm _ _ hext⟩).1
  have hnorm : ν.map (fun s => (x.sphere s,x.height s)) = (coreLaw Φ ⊗ₘ K).map fun s => s.2.1 := by
    have a1 : ν.map (fun s => s.2.2.1) = (μ ⊗ₘ L).map fun w => w.2.1 :=
      P599.map_pull hsnd (measurable_snd.fst).aemeasurable
    refine a1.trans ?_
    rw [← hpair, Measure.map_map (measurable_snd.fst) mpair]; rfl
  have hinput : ν.map (surfaceInput x) = (μ ⊗ₘ L).map fun w => (R.tree Φ w.1,w.2) := by
    have m1 : Measurable fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2) := measurable_fst.prodMk measurable_snd.snd
    have a1 := congrArg (Measure.map fun v : S12.PrimaryInput × (Y × EmbeddedPart) => (v.1,v.2.2)) (twin_read μ L ht)
    have mw : Measurable fun w : Y × EmbeddedPart => (R.tree Φ w.1,w) := (ht.comp measurable_fst).prodMk measurable_id
    rw [Measure.map_map m1 (read_measurable ht), Measure.map_map m1 mw] at a1
    refine (Measure.map_congr ?_).trans a1
    filter_upwards [hEx] with s a2
    exact Prod.ext rfl a2
  have hexp : K13.HasExploration (ν.map (surfaceInput x)) := by
    rw [hinput, K15.drawn_law μ K hq (t := R.tree Φ) (f := coreTree Φ) (by change AEMeasurable (coreTree Φ) (R.law.map R.q); rw [hl]; exact P1854.tree_meas h) htree]
    change K13.HasExploration ((R.law.map R.q ⊗ₘ K).map _)
    rw [hl]; exact hE
  refine ⟨Y × (Y × EmbeddedPart), inferInstance, inferInstance, x, ?_, rfl, ?_, ?_, fun s => R.q s.1, hq.comp measurable_fst, hl1, ?_⟩
  · refine ⟨hprim, fun a => ?_, (sources_measurable h hq).comp measurable_fst, measurable_snd.snd.fst.fst, measurable_snd.snd.fst.snd,
      ?_, ?_, ?_, hexp, ?_, ?_⟩
    · exact measurable_iff_comap_le.1 ((pastRead_measurable ht a).comp measurable_fst)
    · rw [hxlaw, hnorm]; exact hK.small
    · rw [hxlaw, hnorm]; exact hK.large
    · let n : Y → S12.PrimaryInput × (ℕ → UnmarkedSample) := fun y => (R.tree Φ y,fun j => forgetMarks (R.x j y))
      have hn : Measurable n := ht.prodMk (measurable_pi_iff.2 fun j => P538.forgetMarks_measurable.comp (hx' j).1)
      refine ⟨fresh μ L (R.tree Φ), inferInstance, ?_⟩
      have a1 := twin_neutral μ L ht hn fun _ => rfl
      have a2 : ν.map (neutralPast x) = μ.map n := P599.map_pull hfst hn.aemeasurable
      have a3 : ν.map (fun s => (neutralPast x s,embeddedPart x s)) = ν.map fun s => (n s.1,s.2.2) :=
        Measure.map_congr (hEx.mono fun s hs => Prod.ext rfl hs)
      rw [hxlaw, a2, a3]; exact a1
    · let n : Y → S12.PrimaryInput × (ℕ → PalmSample) := fun y => (R.tree Φ y,fun j => R.x j y)
      have hn : Measurable n := ht.prodMk (measurable_pi_iff.2 fun j => (hx' j).1)
      have a0 : ∀ᵐ y ∂μ, FreeMarks (L y) := by
        have := hK.marks
        rw [← hl] at this
        exact ae_of_ae_map hq.aemeasurable this
      exact freeMarks_congr (Eventually.of_forall fun s => rfl) hEx.symm (twin_marks μ L ht a0 hn)
    · refine h4 Ω Z T Φ h h0 _ x (fun s => R.q s.1) (fun s => (pick Φ R s).1) hprim (hq.comp measurable_fst) hl1 ?_
      filter_upwards [hgood, hpick, hy1, hEx] with s a1 a2 a3 a4
      refine ⟨a3.1, a2.1, a2.2.1, ?_, by rw [a4]; exact a2.2.2.1⟩
      obtain ⟨b1, b2, b3⟩ := a3.2.2
      have a5 : P661.Placed Φ (readRaw R ν) s := ⟨b1, b2, b3⟩
      exact placed_shift a5 (pick Φ R s).2 rfl rfl rfl (fun side w => (a2.2.2.2 side w).symm) (fun j => HEq.rfl)
        fun side => (a1 side).2.2
  · rw [hxlaw, hinput]
    have a0 : ∀ᵐ y ∂μ, EvenFace (L y) := by
      have := hK.face
      rw [← hl] at this
      exact ae_of_ae_map hq.aemeasurable this
    refine ⟨evenRed_of μ L ht a0, P1816.mixedPair_of μ L ht ?_⟩
    have a3 : (μ ⊗ₘ L).map Prod.snd = (coreLaw Φ ⊗ₘ K).map Prod.snd := by
      rw [← hpair, Measure.map_map measurable_snd mpair]; rfl
    rw [a3]; exact hX
  · rw [hxlaw, hinput, ← hpair]
    have t1 : AEMeasurable (coreTree Φ) ((μ ⊗ₘ L).map fun w => R.q w.1) := by
      have e : (μ ⊗ₘ L).map (fun w => R.q w.1) = coreLaw Φ := by
        have e1 : (fun w : Y × EmbeddedPart => R.q w.1) = R.q ∘ Prod.fst := rfl
        rw [e1, ← Measure.map_map hq measurable_fst]
        exact (congrArg (Measure.map R.q) (Measure.fst_compProd μ L)).trans hl
      rw [e]; exact P1854.tree_meas h
    have t2 : AEMeasurable (fun w : Core Z × EmbeddedPart => (coreTree Φ w.1,w.2)) ((μ ⊗ₘ L).map fun w => (R.q w.1,w.2)) := by
      refine AEMeasurable.prodMk ?_ measurable_snd.aemeasurable
      refine AEMeasurable.comp_aemeasurable (g := coreTree Φ) ?_ measurable_fst.aemeasurable
      rw [Measure.map_map measurable_fst mpair]; exact t1
    rw [AEMeasurable.map_map_of_aemeasurable t2 mpair.aemeasurable]
    refine Measure.map_congr ?_
    have hf1 : ∀ᵐ w ∂(μ ⊗ₘ L), R.tree Φ w.1 = coreTree Φ (R.q w.1) := by
      refine ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (p := fun y => R.tree Φ y = coreTree Φ (R.q y)) ?_
      have e2 : (μ ⊗ₘ L).map Prod.fst = μ := Measure.fst_compProd μ L
      rw [e2]; exact htree
    exact hf1.mono fun w hw => Prod.ext hw rfl
  · exact (hfst.quasiMeasurePreserving.ae hQ).mono fun s hs => ⟨R.H s.1, hs, (pick Φ R s).2, fun j p => rfl⟩

end CriticalFK.P2062
#print axioms CriticalFK.P2062.bare_with
