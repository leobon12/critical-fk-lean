import CriticalFK.P598Choice
import CriticalFK.P599Charts
import CriticalFK.P599Family
import CriticalFK.P206Coding

/-! What one block of one chart shows: number of its local pieces and rows, entry data, places. The
charts whose block works for K and whose pieces lie in a window W are Borel in the embedded input and the
marks (`ChartsFromInput`), so an input has a finite measure of (block data, chart, marks). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P598
open I01

/-- Local pieces and local rows of a block, as a number. The lattice is not in it (Lemma 7.12: for
given pieces and rows there are finitely many lattices). -/
def kindCode (q : LocalChartType) : ℕ :=
  Encodable.encode (blockKinds q,(q.1.rows[q.2]).map (localRow q))

/-- The signature of a block with `kindCode` in the place of `localNumber`. -/
abbrev BlockData := ℕ × EntryData × (ℕ → ℕ → Bool)

/-- Codes of places which are whole pieces, or callers below an entry. -/
def wholePart (r : ℕ) : Prop :=
  match refineCode r with
  | .inl _ => True
  | .inr (_,s,t) => s = 0 ∧ t = 1

/-- All pieces of the block, and all callers below its entries, stay inside W. -/
def PlacesInside (W : Set ℂ) (w : ℕ → ℕ → Bool) : Prop :=
  ∃ i, (pt '' W)ᶜ ⊆ ballUnion i ∧ ∀ r, wholePart r → w r i = false

theorem placesInside_measurable (W : Set ℂ) : MeasurableSet {w | PlacesInside W w} := by
  have : {w | PlacesInside W w} = ⋃ i, ⋂ r, {w : ℕ → ℕ → Bool |
      (pt '' W)ᶜ ⊆ ballUnion i ∧ (wholePart r → w r i = false)} := by
    ext w
    simp only [PlacesInside, mem_ofPred_eq, mem_iUnion, mem_iInter]
    exact exists_congr fun i => ⟨fun h r => ⟨h.1,h.2 r⟩,fun h => ⟨(h 0).1,fun r => (h r).2⟩⟩
  rw [this]
  refine .iUnion fun i => .iInter fun r => ?_
  by_cases h1 : (pt '' W)ᶜ ⊆ ballUnion i <;> by_cases h2 : wholePart r <;> simp only [h1, h2, true_and,
    false_and, forall_const, IsEmpty.forall_iff, ofPred_true, ofPred_false, MeasurableSet.univ,
    MeasurableSet.empty]
  exact measurableSet_eq_fun ((measurable_pi_apply i).comp (measurable_pi_apply r)) measurable_const

section Surface
variable {Ω : Type} [MeasurableSpace Ω]

/-- The chart works for K, leaves a reservoir, and its block stays inside W. -/
def Good (g : ReadChart) (x : RawSurfaceData Ω) (K W : Set ℂ) (q : LocalChartType)
    (z : Ω × MosaicMarks) : Prop :=
  P599.Works g x K q z ∧ q.1.HasReservoir ∧ PlacesInside W (blockPlaces g x q.1 q.2 z)

def blockData (g : ReadChart) (x : RawSurfaceData Ω) (L : BlockLimits Ω) (q : LocalChartType)
    (z : Ω × MosaicMarks) : BlockData :=
  (kindCode q,entryData q.1 q.2 (L.cut q.1 z),blockPlaces g x q.1 q.2 z)

/-- Chart, block, embedded input and marks. -/
abbrev Marked := SurfaceInput × (LocalChartType × MosaicMarks)

/-- G and f read the good charts and their block data from the embedded input and the marks. -/
def IsReading (g : ReadChart) (x : RawSurfaceData Ω) (L : BlockLimits Ω) (K W : Set ℂ)
    (G : Set Marked) (f : Marked → BlockData) : Prop :=
  MeasurableSet G ∧ Measurable f ∧ ∀ q, ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw,
    (Good g x K W q z ↔ (surfaceInput x z.1,(q,z.2)) ∈ G) ∧
    (Good g x K W q z → f (surfaceInput x z.1,(q,z.2)) = blockData g x L q z)

theorem reading_exists (h : ChartsFromInput) {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders}
    {L : BlockLimits Ω} (hb : IsSurfaceBlocks .free x T F L) {g : ReadChart} (hg : g ≠ .finite)
    {K : Set ℂ} (hK : IsCompact K) (W : Set ℂ) : ∃ G f, IsReading g x L K W G f := by
  have d₀ : BlockData := (0,((fun _ => 0,fun _ => stepWordPath 0 []),fun _ => freshMode,
      fun _ _ => .inl ()),fun _ _ => false)
  have one : ∀ q : LocalChartType, ∃ (G : Set (SurfaceInput × MosaicMarks))
      (f : SurfaceInput × MosaicMarks → BlockData), MeasurableSet G ∧ Measurable f ∧
      ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, (Good g x K W q z ↔ markedInput x z ∈ G) ∧
        (Good g x K W q z → f (markedInput x z) = blockData g x L q z) := by
    rintro ⟨c,b⟩
    by_cases hc : c.Separable ∧ c.HasReservoir
    swap
    · refine ⟨∅,fun _ => d₀,.empty,measurable_const,ae_of_all _ fun z => ?_⟩
      have : ¬ Good g x K W ⟨c,b⟩ z := fun hw => hc ⟨hw.1.1,hw.2.1⟩
      exact ⟨by simp [this],fun hw => absurd hw this⟩
    obtain ⟨⟨S,hS,h1⟩,⟨C,hC,h2⟩,h3⟩ := h .free Ω x T F L hb c hc.1
    obtain ⟨⟨w,hw,h4⟩,h5⟩ := h3 g hg b
    obtain ⟨S',hS',h6⟩ := h5 K hK
    refine ⟨S ∩ S' ∩ {v | PlacesInside W (w v)},fun v => (kindCode ⟨c,b⟩,entryData c b (C v),w v),
      (hS.inter hS').inter (hw (placesInside_measurable W)),
      measurable_const.prodMk (((P599.entryData_measurable c b).comp hC).prodMk hw),?_⟩
    filter_upwards [h1,ae_imp_of_ae_restrict h2,ae_imp_of_ae_restrict h4,ae_imp_of_ae_restrict h6]
      with z e1 e2 e3 e4
    have hm : (∃ bound, z ∈ stableChartEvent x.primary c bound) →
        z ∈ ⋃ bound, stableChartEvent x.primary c bound := fun h => mem_iUnion.2 h
    refine ⟨⟨fun hz => ⟨⟨e1.1 hz.1.2.1,(e4 (hm hz.1.2.1)).1 hz.1.2.2⟩,?_⟩,fun hz => ?_⟩,fun hz => ?_⟩
    · have := hz.2.2
      change PlacesInside W (w (markedInput x z))
      rw [← e3 (hm hz.1.2.1)]; exact this
    · have hs := e1.2 hz.1.1
      refine ⟨⟨hc.1,hs,(e4 (hm hs)).2 hz.1.2⟩,hc.2,?_⟩
      have := hz.2
      change PlacesInside W (w (markedInput x z)) at this
      rw [← e3 (hm hs)] at this; exact this
    · simp only [blockData, e2 (hm hz.1.2.1), e3 (hm hz.1.2.1)]
  choose G f hG hf he using one
  have hswap : Measurable fun v : Marked => (v.2.1,(v.1,v.2.2)) := by fun_prop
  refine ⟨{v | (v.1,v.2.2) ∈ G v.2.1},fun v => f v.2.1 (v.1,v.2.2),?_,?_,fun q => he q⟩
  · have : MeasurableSet {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ G t.1} := by
      have h1 : {t : LocalChartType × (SurfaceInput × MosaicMarks) | t.2 ∈ G t.1} =
          ⋃ q, {q} ×ˢ G q := by ext ⟨q,t⟩; simp
      rw [h1]
      exact .iUnion fun q => (measurableSet_singleton q).prod (hG q)
    exact hswap this
  · exact (measurable_from_prod_countable_right (f := fun t : LocalChartType ×
      (SurfaceInput × MosaicMarks) => f t.1 t.2) hf).comp hswap

end Surface

/-- A probability on charts and marks with the null sets of the neutral measure. -/
def chartWeight : Measure (LocalChartType × MosaicMarks) :=
  have := P599.marks_sfinite
  ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw).toFinite

instance : IsFiniteMeasure chartWeight := by unfold chartWeight; infer_instance

theorem weight_ac : chartWeight ≪ (Measure.count : Measure LocalChartType).prod mosaicMarkLaw := by
  have := P599.marks_sfinite
  exact toFinite_absolutelyContinuous _

/-- All good charts of one input, with their block data. -/
def chartKernel (G : Set Marked) (f : Marked → BlockData) :
    Kernel SurfaceInput (BlockData × (LocalChartType × MosaicMarks)) :=
  if hG : MeasurableSet G then
    ((Kernel.id ×ₖ Kernel.const SurfaceInput chartWeight).restrict hG).map fun v => (f v,v.2) else 0

instance (G : Set Marked) (f : Marked → BlockData) : IsFiniteKernel (chartKernel G f) := by
  unfold chartKernel; split_ifs <;> infer_instance

theorem chartKernel_apply {G : Set Marked} {f : Marked → BlockData} (hG : MeasurableSet G)
    (hf : Measurable f) (v : SurfaceInput) {B : Set (BlockData × (LocalChartType × MosaicMarks))}
    (hB : MeasurableSet B) :
    chartKernel G f v B = chartWeight {e | (v,e) ∈ G ∧ (f (v,e),e) ∈ B} := by
  have hm : Measurable fun v : Marked => (f v,v.2) := hf.prodMk measurable_snd
  rw [chartKernel, dite_eq_left hG, Kernel.map_apply _ hm, Measure.map_apply hm hB,
    Kernel.restrict_apply' _ hG _ (hm hB), Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
    Measure.dirac_prod, Measure.map_apply measurable_prodMk_left ((hm hB).inter hG)]
  congr 1
  ext e
  exact and_comm

instance fieldInput_standard : StandardBorelSpace FieldInput := by
  have h1 : StandardBorelSpace S10.AuxiliaryField := P206.auxiliary_standardBorel
  have h2 : StandardBorelSpace S10.Wall := P206.wall_standardBorel
  have h3 : StandardBorelSpace SurfaceInput := P599.surfaceInput_standard
  have h4 : StandardBorelSpace S10.WallSystem := by unfold S10.WallSystem; infer_instance
  infer_instance

instance fieldInput_nonempty : Nonempty FieldInput := by
  have h1 : Nonempty ST3.Loop := ⟨ST3.loopOf (ContinuousMap.const _ (Classical.arbitrary _))⟩
  have h2 : Nonempty S09.SphereSample := inferInstance
  have h3 : Nonempty S09.SphereMarked := ⟨(h2.some,h1.some,false)⟩
  have h4 : Nonempty S10.WallSample := inferInstance
  exact ⟨((S12.emptyPrimary,((h3.some,0),fun _ _ => false)),h4.some)⟩

instance blockData_standard : StandardBorelSpace BlockData := by
  infer_instance

instance blockData_nonempty : Nonempty BlockData :=
  ⟨(0,((fun _ => 0,fun _ => stepWordPath 0 []),fun _ => freshMode,fun _ _ => .inl ()),fun _ _ => false)⟩

/-- The same kernel on inputs with the added field. -/
def fieldChartKernel (G : Set Marked) (f : Marked → BlockData) :
    Kernel FieldInput (BlockData × (LocalChartType × MosaicMarks)) :=
  (chartKernel G f).comap Prod.fst measurable_fst

instance (G : Set Marked) (f : Marked → BlockData) : IsFiniteKernel (fieldChartKernel G f) := by
  unfold fieldChartKernel; infer_instance

end CriticalFK.P598
