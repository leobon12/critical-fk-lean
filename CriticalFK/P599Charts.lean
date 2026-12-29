import CriticalFK.P599Fields
import CriticalFK.P599Choice
import CriticalFK.P599Entry
import CriticalFK.P589Surface

/-! With shared chart functions the local signature is one Borel function of the embedded input and the
marks for all surfaces of a family, and so is the profile kernel through it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P599
open I01

/-- Block b of the chart c is separable, stable at the sample, and covers K. -/
def Works {Ω : Type} [MeasurableSpace Ω] (g : ReadChart) (x : RawSurfaceData Ω) (K : Set ℂ)
    (q : LocalChartType) (z : Ω × MosaicMarks) : Prop :=
  q.1.Separable ∧ (∃ bound, z ∈ stableChartEvent x.primary q.1 bound) ∧
    BlockProtects g x q.1 q.2 K z

theorem signature_shared (h : SharedCharts) (g : ReadChart) (hg : g ≠ .finite) (K : Set ℂ)
    (hK : IsCompact K) (q : LocalChartType) :
    ∃ (G : Set (SurfaceInput × MosaicMarks)) (σ : SurfaceInput × MosaicMarks → LocalSignature),
      MeasurableSet G ∧ Measurable σ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders)
        (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L →
        ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (Works g x K q z ↔ markedInput x z ∈ G) ∧
          (Works g x K q z → localSignature g x L q.1 q.2 z = σ (markedInput x z)) := by
  obtain ⟨c,b⟩ := q
  by_cases hc : c.Separable
  swap
  · have σ₀ : LocalSignature := (0,((fun _ => 0,fun _ => stepWordPath 0 []),fun _ => freshMode,
      fun _ _ => .inl ()),fun _ _ => false)
    refine ⟨∅,fun _ => σ₀,.empty,measurable_const,fun Ω _ x T F L _ => ae_of_all _ fun z => ?_⟩
    have : ¬ Works g x K ⟨c,b⟩ z := fun hw => hc hw.1
    exact ⟨by simp [this],fun hw => absurd hw this⟩
  obtain ⟨⟨S,hS,h1⟩,⟨C,hC,h2⟩,h3⟩ := h .free c hc
  obtain ⟨⟨W,hW,h4⟩,h5⟩ := h3 g hg b
  obtain ⟨S',hS',h6⟩ := h5 K hK
  refine ⟨S ∩ S',fun v => (localNumber ⟨c,b⟩,entryData c b (C v),W v),hS.inter hS',
    measurable_const.prodMk (((entryData_measurable c b).comp hC).prodMk hW),
    fun Ω _ x T F L hb => ?_⟩
  filter_upwards [h1 Ω x T F L hb,ae_imp_of_ae_restrict (h2 Ω x T F L hb),
    ae_imp_of_ae_restrict (h4 Ω x T F L hb),ae_imp_of_ae_restrict (h6 Ω x T F L hb)]
    with z e1 e2 e3 e4
  have hm : (∃ bound, z ∈ stableChartEvent x.primary c bound) →
      z ∈ ⋃ bound, stableChartEvent x.primary c bound := fun h => mem_iUnion.2 h
  refine ⟨⟨fun hw => ⟨e1.1 hw.2.1,(e4 (hm hw.2.1)).1 hw.2.2⟩,
    fun hw => ⟨hc,e1.2 hw.1,(e4 (hm (e1.2 hw.1))).2 hw.2⟩⟩,fun hw => ?_⟩
  simp only [localSignature, e2 (hm hw.2.1), e3 (hm hw.2.1)]

theorem marked_law {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) [SFinite x.primary.law]
    (hφ : AEMeasurable (surfaceInput x) x.primary.law) :
    AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw) ∧
    (x.primary.law.prod mosaicMarkLaw).map (markedInput x) =
      (x.primary.law.map (surfaceInput x)).prod mosaicMarkLaw := by
  have := marks_sfinite
  constructor
  · exact (hφ.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable
  · have h := map_compProd_pull x.primary.law (Kernel.const Ω mosaicMarkLaw)
      (Kernel.const SurfaceInput mosaicMarkLaw) hφ (ae_of_all _ fun ω => rfl)
    have : SFinite (x.primary.law.map (surfaceInput x)) := by
      rw [Measure.map_congr hφ.ae_eq_mk]; infer_instance
    rw [Measure.compProd_const, Measure.compProd_const] at h
    exact h

/-- The profile kernel of a surface at almost every input and marks, through the shared signature. -/
theorem kernel_shared {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    [IsFiniteMeasure x.primary.law] (hφ : AEMeasurable (surfaceInput x) x.primary.law)
    (g : ReadChart) (K : Set ℂ) (T : CostUnits) (L : BlockLimits Ω) (q : LocalChartType)
    (G : Set (SurfaceInput × MosaicMarks)) (σ : SurfaceInput × MosaicMarks → LocalSignature)
    (hG : MeasurableSet G) (hσ : Measurable σ)
    (h : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (Works g x K q z ↔ markedInput x z ∈ G) ∧
      (Works g x K q z → localSignature g x L q.1 q.2 z = σ (markedInput x z)))
    (Q : Kernel LocalSignature SurfaceProfiles) [IsMarkovKernel Q]
    (hQ : q.1.Separable → ∀ᵐ z ∂allChartMeasure x.primary q.1, BlockProtects g x q.1 q.2 K z →
      profileKernel x g T K (surfaceInput x z.1) = Q (localSignature g x L q.1 q.2 z)) :
    ∀ᵐ v ∂(x.primary.law.map (surfaceInput x)).prod mosaicMarkLaw,
      v ∈ G → profileKernel x g T K v.1 = Q (σ v) := by
  obtain ⟨hm,he⟩ := marked_law x hφ
  have hs : MeasurableSet {v : SurfaceInput × MosaicMarks |
      v ∈ G → profileKernel x g T K v.1 = Q (σ v)} := by
    have := P323.probabilityMeasure_standardBorel SurfaceProfiles
    let f₁ : SurfaceInput × MosaicMarks → ProbabilityMeasure SurfaceProfiles :=
      fun v => ⟨profileKernel x g T K v.1,inferInstance⟩
    let f₂ : SurfaceInput × MosaicMarks → ProbabilityMeasure SurfaceProfiles :=
      fun v => ⟨Q (σ v),inferInstance⟩
    have h1 : Measurable f₁ :=
      ((profileKernel x g T K).measurable.comp measurable_fst).subtype_mk
    have h2 : Measurable f₂ :=
      (Q.measurable.comp hσ).subtype_mk
    have h3 := hG.compl.union (measurableSet_eq_fun (f := f₁) (g := f₂) h1 h2)
    convert h3 using 1
    ext v
    exact ⟨fun h => (em (v ∈ G)).elim (fun hv => .inr (Subtype.ext (h hv))) .inl,
      fun h hv => h.elim (fun hn => absurd hv hn) fun e => congrArg Subtype.val e⟩
  rw [← he]
  refine (ae_map_iff hm hs).2 ?_
  by_cases hc : q.1.Separable
  · filter_upwards [h,ae_imp_of_ae_restrict (hQ hc)] with z h1 h2 hz
    have hw := h1.1.2 hz
    rw [← h1.2 hw]
    exact h2 (mem_iUnion.2 hw.2.1) hw.2.2
  · filter_upwards [h] with z h1 hz
    exact absurd (h1.1.2 hz).1 hc

/-- Catalogue from the conditional law. -/
theorem atomLaw_of {V L Y : Type} [MeasurableSpace V] [MeasurableSpace L] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y] (ρ : Measure V) [IsProbabilityMeasure ρ] {l : V → L}
    {y y' : V → Y} (hl : Measurable l) (hy : Measurable y) (he : y' =ᵐ[ρ] y)
    (C : S14.AtomCatalogue L Y) (hC : C.IsMeasurable)
    (h : ∀ᵐ a ∂ρ.map l, C.ValidAt a ∧ C.law a = condDistrib y l ρ a) : IsAtomLaw ρ l y' C := by
  have h' := ae_of_ae_map hl.aemeasurable h
  refine ⟨hC,h'.mono fun v hv => hv.1,fun A hA => ?_⟩
  have h1 : ρ {v | (l v,y' v) ∈ A} = ρ {v | (l v,y v) ∈ A} := by
    refine measure_congr ?_
    filter_upwards [he] with v hv
    exact propext (show (l v,y' v) ∈ A ↔ (l v,y v) ∈ A by rw [hv])
  rw [h1]
  have h2 := Measure.map_apply (μ := ρ) (hl.prodMk hy) hA
  change _ = ρ {v | (l v,y v) ∈ A} at h2
  rw [← h2, ← compProd_map_condDistrib hl.aemeasurable hy.aemeasurable, Measure.compProd_apply hA,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hA) hl]
  exact lintegral_congr_ae (h'.mono fun v hv => by
    simp only []
    rw [hv.2]; rfl)

end CriticalFK.P599
