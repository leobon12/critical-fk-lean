import CriticalFK.P1548Defs
import CriticalFK.P599Plan
import CriticalFK.P1994Borel

/-! P1548: one Borel set of (input, chart, marks) and one Borel function read the good charts and their block data for ALL surfaces of random size (`shared_reading`), from the pieces of the plan P599.
`Shows x q z d`: the block data d are those of the block q at the point z, with the limit of the finite cuts; no block limits L are needed. So an extraction may be exchanged for one with the
same input law on a standard Borel space. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1548
open I01 P599
open P598 (Marked BlockData Good blockData kindCode PlacesInside)

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

/-- d are the data of the block q at z: kinds and rows, entries of the limit of the finite cuts, places. -/
def Shows (x : RawSurfaceData Ω) (q : LocalChartType) (z : Ω × MosaicMarks) (d : BlockData) : Prop :=
  d.1 = kindCode q ∧ (∃ C : ChartCut q.1, Tendsto (fun j => finiteChartCut q.1 (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 C) ∧ d.2.1 = entryData q.1 q.2 C) ∧
    d.2.2 = blockPlaces .marks x q.1 q.2 z

/-- What a common reading (G₀,f₀) does at one point. -/
def ReadAt (G₀ : Set Marked) (f₀ : Marked → BlockData) (x : RawSurfaceData Ω) (K W : Set ℂ) (q : LocalChartType) (z : Ω × MosaicMarks) : Prop :=
  (Good .marks x K W q z ↔ (surfaceInput x z.1,(q,z.2)) ∈ G₀) ∧ (Good .marks x K W q z → Shows x q z (f₀ (surfaceInput x z.1,(q,z.2))))

end Surface

/-- **One reading for all surfaces of random size.** -/
theorem shared_reading (g1 : P599.Gap1) (g2 : P599.Gap2) (g3 : P599.Gap3) (g4 : P599.Gap4) (g5 : P599.Gap5) (g6 : P599.Gap6) (g8 : P599.Gap8)
    (h1 : ChartCutBorel) (h2 : BlockReadoutBorel) {K : Set ℂ} (hK : IsCompact K) (W : Set ℂ) :
    ∃ (G₀ : Set Marked) (f₀ : Marked → BlockData), MeasurableSet G₀ ∧ Measurable f₀ ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ q, (∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, ReadAt G₀ f₀ x K W q z) ∧
        ∀ T F L, IsSurfaceBlocks .free x T F L → ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, Good .marks x K W q z → f₀ (surfaceInput x z.1,(q,z.2)) = blockData .marks x L q z := by
  have d₀ : BlockData := (0,((fun _ => 0,fun _ => stepWordPath 0 []),fun _ => freshMode,fun _ _ => .inl ()),fun _ _ => false)
  have one : ∀ q : LocalChartType, ∃ (G : Set (SurfaceInput × MosaicMarks)) (f : SurfaceInput × MosaicMarks → BlockData), MeasurableSet G ∧ Measurable f ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
        (∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (Good .marks x K W q z ↔ markedInput x z ∈ G) ∧ (Good .marks x K W q z → Shows x q z (f (markedInput x z)))) ∧
        ∀ T F L, IsSurfaceBlocks .free x T F L → ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, Good .marks x K W q z → f (markedInput x z) = blockData .marks x L q z := by
    rintro ⟨c,b⟩
    by_cases hc : c.Separable ∧ c.HasReservoir
    swap
    · have no : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) z, ¬ Good .marks x K W ⟨c,b⟩ z := fun _ _ _ _ hw => hc ⟨hw.1.1,hw.2.1⟩
      exact ⟨∅,fun _ => d₀,.empty,measurable_const,fun Ω _ x _ => ⟨ae_of_all _ fun z => ⟨by simp [no],fun h => absurd h (no _ _ _)⟩,fun _ _ _ _ => ae_of_all _ fun z h => absurd h (no _ _ _)⟩⟩
    -- success
    choose S hS hSl using g3 .free c hc.1
    -- cut
    obtain ⟨A,hA,hAl⟩ := g1 .free c hc.1
    obtain ⟨B,hB,hBl⟩ := g2 .free c hc.1
    have hm := (hA.comp treeMarks_measurable).prodMk (hB.comp treeMarks_measurable)
    -- places
    have hr (r : ℕ) : SharedPlaces .free c fun x P m => refinedCell c b x P m (refineCode r) := by
      rcases refineCode r with ⟨i,a⟩ | ⟨k,s,t⟩
      · exact g4 .free c hc.1 b i a
      · exact g5 .free c hc.1 b k s t
    choose V hV hVl using hr
    let w : SurfaceInput × MosaicMarks → ℕ → ℕ → Bool := fun v r => P591.gaugeRead .marks (inputSphere v,V r v)
    have hw : Measurable w := measurable_pi_iff.2 fun r => (P591.gaugeRead_measurable .marks).comp (inputSphere_measurable.prodMk (hV r))
    -- protection
    obtain ⟨O,hO,hOl⟩ := g6 .free c hc.1 b
    choose O' hO' hOl' using g8 .free c hc.1
    let Pr : SurfaceInput × MosaicMarks → Prop := fun v => (∃ l, IGBlueprint.pt '' K ⊆ ballUnion l ∧ P591.gaugeRead .marks (inputSphere v,O v) l = false) ∧
      ∀ i ∉ c.groups.getD b.val [], ∃ l, IGBlueprint.pt '' K ⊆ ballUnion l ∧ P591.gaugeRead .marks (inputSphere v,O' i v) l = false
    have hp : MeasurableSet {v | Pr v} := P591.protects_measurable ((P591.gaugeRead_measurable .marks).comp (inputSphere_measurable.prodMk hO))
      (fun i => (P591.gaugeRead_measurable .marks).comp (inputSphere_measurable.prodMk (hO' i))) (IGBlueprint.pt '' K) (c.groups.getD b.val [])
    refine ⟨(⋃ n, treeMarks ⁻¹' S n) ∩ {v | Pr v} ∩ {v | PlacesInside W (w v)},fun v => (kindCode ⟨c,b⟩,entryData c b (A (treeMarks v),B (treeMarks v)),w v),
      ((MeasurableSet.iUnion fun n => treeMarks_measurable (hS n)).inter hp).inter (hw (P598.placesInside_measurable W)),
      measurable_const.prodMk (((P599.entryData_measurable c b).comp hm).prodMk hw),fun Ω _ x hx => ?_⟩
    have mp := marked_of_surface .free x hx
    have cut : ∀ᵐ z ∂allChartMeasure x.primary c, Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop
        (𝓝 ((fun v => (A (treeMarks v),B (treeMarks v))) (markedInput x z))) := by
      filter_upwards [hAl Ω x.primary mp,hBl Ω x.primary mp] with z hz hz' using hz.prodMk_nhds hz'
    have places : ∀ᵐ z ∂allChartMeasure x.primary c, blockPlaces .marks x c b z = w (markedInput x z) := by
      filter_upwards [ae_all_iff.2 fun r => hVl r Ω x hx] with z hz
      funext r
      change P591.placesOf (spatialUpperLimit fun j => gaugePlacement .marks x z.1 j '' refinedCell c b (x.primary.finite j z.1) (x.primary.scale j) z.2 (refineCode r)) = _
      rw [P591.gaugePlacement_image,P591.gaugeRead_eq,hz r]
      rfl
    have prot := (hOl Ω x hx).and (ae_all_iff.2 fun i => hOl' i Ω x hx)
    have stab : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (∃ bound, z ∈ stableChartEvent x.primary c bound) ↔ markedInput x z ∈ ⋃ n, treeMarks ⁻¹' S n := by
      filter_upwards [ae_all_iff.2 fun n => hSl n Ω x.primary mp] with z hz
      rw [mem_iUnion]
      refine exists_congr fun n => ⟨fun h => ?_,fun h => (hz n).mono fun j hj => hj.2 h⟩
      obtain ⟨j,hj,hj'⟩ := ((show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c n j from h).and (hz n)).exists
      exact hj'.1 hj
    have mem : ∀ {z}, (∃ bound, z ∈ stableChartEvent x.primary c bound) → z ∈ ⋃ bound, stableChartEvent x.primary c bound := fun h => mem_iUnion.2 h
    refine ⟨?_,fun T F L hb => ?_⟩
    · filter_upwards [stab,ae_imp_of_ae_restrict cut,ae_imp_of_ae_restrict places,ae_imp_of_ae_restrict prot] with z e1 e2 e3 e4
      have e5 : (∃ bound, z ∈ stableChartEvent x.primary c bound) → (BlockProtects .marks x c b K z ↔ Pr (markedInput x z)) := fun h => by
        obtain ⟨a1,a2⟩ := e4 (mem h)
        have a2' : ∀ i, P591.placesOf (spatialUpperLimit fun j => x.primary.placement z.1 j '' P591.pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2) = O' i (markedInput x z) := a2
        rw [P591.protects_iff .marks x c b K hK z,a1]
        simp only [a2']
        exact Iff.rfl
      refine ⟨⟨fun hz => ⟨⟨e1.1 hz.1.2.1,(e5 hz.1.2.1).1 hz.1.2.2⟩,?_⟩,fun hz => ?_⟩,fun hz => ⟨rfl,⟨_,e2 (mem hz.1.2.1),rfl⟩,(e3 (mem hz.1.2.1)).symm⟩⟩
      · have := hz.2.2
        change PlacesInside W (w (markedInput x z))
        rw [← e3 (mem hz.1.2.1)]; exact this
      · have hs := e1.2 hz.1.1
        refine ⟨⟨hc.1,hs,(e5 hs).2 hz.1.2⟩,hc.2,?_⟩
        have := hz.2
        change PlacesInside W (w (markedInput x z)) at this
        rw [← e3 (mem hs)] at this; exact this
    · filter_upwards [ae_imp_of_ae_restrict (Cut.cut_eq h1 h2 hb c _ hm cut),ae_imp_of_ae_restrict places] with z e2 e3 hz
      simp only [blockData, e2 (mem hz.1.2.1), e3 (mem hz.1.2.1)]
      rfl
  choose G f hG hf he using one
  have hswap : Measurable fun v : Marked => (v.2.1,(v.1,v.2.2)) := by fun_prop
  refine ⟨{v | (v.1,v.2.2) ∈ G v.2.1},fun v => f v.2.1 (v.1,v.2.2),?_,?_,fun Ω _ x hx q => he q Ω x hx⟩
  · have : MeasurableSet {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ G t.1} := by
      have h1 : {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ G t.1} = ⋃ q, {q} ×ˢ G q := by ext ⟨q,t⟩; simp
      rw [h1]
      exact .iUnion fun q => (measurableSet_singleton q).prod (hG q)
    exact hswap this
  · exact (measurable_from_prod_countable_right (f := fun t : LocalChartType × (SurfaceInput × MosaicMarks) => f t.1 t.2) hf).comp hswap

end CriticalFK.P1548
#print axioms CriticalFK.P1548.shared_reading
