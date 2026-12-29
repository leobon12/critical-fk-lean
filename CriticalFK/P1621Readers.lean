import CriticalFK.P1621Repair
import CriticalFK.P599Plan
import CriticalFK.P705Fields

/-! `UniversalReaders`, the repaired text of `P701.Gap2`, from six pieces and two named steps. The first three pieces are
Gap1 to Gap3 of P599 with the Borel function chosen before the KIND of the surface, so that one function serves random size and
all sequences of exact sizes; they imply those of P599. The other three read places in the chart `marks` from tree, marked
sphere and chart marks alone: the given limit cells of a surface may be larger than the limits of the finite cells and
differ between two surfaces, so they are not used. The pieces are NOT proved. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1621
open I01 P701
open P591 (placesOf uncovered CutEntries)
open P599 (FlagSets IsMarked)

/-- The axes converge to one Borel function of tree and marks, for all kinds. Idea: see `P599.Gap1`. -/
def Axes : Prop :=
  ∀ c : FiniteChartCode, c.Separable →
    ∃ A : S12.PrimaryInput × MosaicMarks → ChartScales, Measurable A ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂allChartMeasure p c, Tendsto
          (fun j => finiteScales c (p.finite j z.1) (p.scale j) z.2) atTop
          (𝓝 (A ((p.limit z.1).tree,z.2)))

/-- The entries of the cut converge to one Borel function of tree and marks, for all kinds. Idea: see `P599.Gap2`. -/
def Entries : Prop :=
  ∀ c : FiniteChartCode, c.Separable →
    ∃ B : S12.PrimaryInput × MosaicMarks → CutEntries c, Measurable B ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂allChartMeasure p c, Tendsto
          (fun j => (finiteChartCut c (p.finite j z.1) (p.scale j) z.2).2) atTop
          (𝓝 (B ((p.limit z.1).tree,z.2)))

/-- The chart event is constant from some size on and is read by one Borel set, for all kinds. Idea: see `P599.Gap3`. -/
def Events : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ bound : ℕ,
    ∃ S : Set (S12.PrimaryInput × MosaicMarks), MeasurableSet S ∧
      ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω), IsMarked κ p →
        ∀ᵐ z ∂p.law.prod mosaicMarkLaw,
          ∀ᶠ j in atTop, (z ∈ finiteChartEvent p c bound j ↔ ((p.limit z.1).tree,z.2) ∈ S)

/-- One Borel function of tree, marked sphere and chart marks gives the places, in the chart `marks`, of the limit of A. -/
def ViewPlaces (c : FiniteChartCode) (A : FlagSets) : Prop :=
  ∃ W : ChartView → ℕ → Bool, Measurable W ∧
    ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface κ x →
      ∀ᵐ z ∂allChartMeasure x.primary c,
        placesOf (spatialUpperLimit fun j => gaugePlacement .marks x z.1 j ''
          A (x.primary.finite j z.1) (x.primary.scale j) z.2) = W (chartView x z)

/-- Places of the callers below the entries. Idea: `P599.Gap4`, with one more step: the limit of a cell is the closure of the
loops of the sphere which lie in it, and these are found by their areas, which the tree knows and which are distinct. -/
def Cells : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (i : ℕ) (a : S12.Address),
    ViewPlaces c fun x P m => refinedCell c b x P m (.inl (i,a))

/-- Places of the parts of the pieces. Idea: `P599.Gap5`, with the cells read as in `Cells`. -/
def Parts : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (b : Fin c.blocks) (k : ℕ) (s t : ℚ),
    ViewPlaces c fun x P m => refinedCell c b x P m (.inr (k,s,t))

/-- Places of the flags which a block does not cover. Idea: `P599.Gap6`, with the cells read as in `Cells`. -/
def Outside : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ b : Fin c.blocks, ViewPlaces c fun x P m => uncovered c b x P m

/-- Places of a piece with its star. Idea: `P599.Gap8`, with the cells read as in `Cells`. -/
def Pieces : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ i : ℕ, ViewPlaces c fun x P m => P591.pieceRegion c i x P m

theorem gap1_of (h : Axes) : P599.Gap1 := fun κ c hc =>
  let ⟨A,hA,h⟩ := h c hc
  ⟨A,hA,fun Ω _ p hp => h κ Ω p hp⟩

theorem gap2_of (h : Entries) : P599.Gap2 := fun κ c hc =>
  let ⟨B,hB,h⟩ := h c hc
  ⟨B,hB,fun Ω _ p hp => h κ Ω p hp⟩

theorem gap3_of (h : Events) : P599.Gap3 := fun κ c hc bound =>
  let ⟨S,hS,h⟩ := h c hc bound
  ⟨S,hS,fun Ω _ p hp => h κ Ω p hp⟩

/-- Tree and marks inside the view of a chart. -/
def treeOf (v : ChartView) : S12.PrimaryInput × MosaicMarks := (v.1.2,v.2)

theorem treeOf_measurable : Measurable treeOf := measurable_fst.snd.prodMk measurable_snd

theorem protects_marks {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode)
    (b : Fin c.blocks) (K : Set ℂ) (hK : IsCompact K) (z : Ω × MosaicMarks) :
    BlockProtects .marks x c b K z ↔ (∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
      placesOf (spatialUpperLimit fun j => gaugePlacement .marks x z.1 j ''
        uncovered c b (x.primary.finite j z.1) (x.primary.scale j) z.2) l = false) ∧
      ∀ i, i ∉ c.groups.getD b.val [] → ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧
        placesOf (spatialUpperLimit fun j => gaugePlacement .marks x z.1 j ''
          P591.pieceRegion c i (x.primary.finite j z.1) (x.primary.scale j) z.2) l = false := by
  rw [P591.protects_iff .marks x c b K hK z]
  simp only [P591.gaugePlacement_image,P591.gaugeRead_eq]

/-- Some cut, for the charts which are not separable. -/
theorem cut_nonempty (c : FiniteChartCode) : Nonempty (ChartCut c) :=
  ⟨((fun _ => 0,fun _ => 0,fun _ => stepWordPath 0 []),
    (fun _ _ => (false,(false,false),fun _ => .inl (),fun _ => .inl ())),fun _ _ _ => .inl ())⟩

/-- The readers of one chart. -/
theorem readers_of_chart (g1 : Axes) (g2 : Entries) (g3 : Events) (g4 : Cells) (g5 : Parts) (g6 : Outside) (g7 : Pieces)
    (h1 : I01.ChartCutBorel) (h2 : I01.BlockReadoutBorel) (c : FiniteChartCode) :
    ∃ (S : Set ChartView) (C : ChartView → ChartCut c)
      (W : Fin c.blocks → ChartView → ℕ → ℕ → Bool) (D : Fin c.blocks → Set ℂ → Set ChartView),
      (MeasurableSet S ∧ Measurable C ∧
        ∀ b, Measurable (W b) ∧ ∀ K, IsCompact K → MeasurableSet (D b K)) ∧
      (c.Separable → ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω)
        (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
        (∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw,
          s ∈ (⋃ bound, stableChartEvent x.primary c bound) ↔ chartView x s ∈ S) ∧
        ∀ᵐ s ∂allChartMeasure x.primary c, L.cut c s = C (chartView x s) ∧
          ∀ b, blockPlaces .marks x c b s = W b (chartView x s) ∧
            ∀ K : Set ℂ, IsCompact K → (BlockProtects .marks x c b K s ↔ chartView x s ∈ D b K)) := by
  by_cases hc : c.Separable
  swap
  · exact ⟨∅,fun _ => Classical.choice (cut_nonempty c),fun _ _ _ _ => false,fun _ _ => ∅,
      ⟨.empty,measurable_const,fun _ => ⟨measurable_const,fun _ _ => .empty⟩⟩,fun h => (hc h).elim⟩
  choose S hS he using g3 c hc
  obtain ⟨A,hA,hAl⟩ := g1 c hc
  obtain ⟨B,hB,hBl⟩ := g2 c hc
  have hr (b : Fin c.blocks) (r : ℕ) : ViewPlaces c fun x P m => refinedCell c b x P m (refineCode r) := by
    rcases refineCode r with ⟨i,a⟩ | ⟨k,s,t⟩
    · exact g4 c hc b i a
    · exact g5 c hc b k s t
  choose W hW hWe using hr
  choose U hU hUe using g6 c hc
  choose U' hU' hUe' using g7 c hc
  have hm := (hA.comp P599.treeMarks_measurable).prodMk (hB.comp P599.treeMarks_measurable)
  refine ⟨⋃ n, treeOf ⁻¹' S n,fun v => (A (treeOf v),B (treeOf v)),fun b v r => W b r v,
    fun b K => {v | (∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧ U b v l = false) ∧
      ∀ i, i ∉ c.groups.getD b.val [] → ∃ l, (IGBlueprint.pt '' K : Set ST1.Sphere) ⊆ ballUnion l ∧ U' i v l = false},
    ⟨.iUnion fun n => treeOf_measurable (hS n),
      (hA.comp treeOf_measurable).prodMk (hB.comp treeOf_measurable),
      fun b => ⟨measurable_pi_iff.2 fun r => hW b r,fun K _ => P591.protects_measurable (hU b) hU' _ _⟩⟩,
    fun _ κ Ω _ x T F L hb => ⟨?_,?_⟩⟩
  · have hp := P599.marked_of_surface κ x hb.1
    filter_upwards [ae_all_iff.2 fun n => he n κ Ω x.primary hp] with z hz
    rw [mem_iUnion,mem_iUnion]
    refine exists_congr fun n => ⟨fun h => ?_,fun h => ?_⟩
    · obtain ⟨j,hj,hj'⟩ := ((show ∀ᶠ j in atTop, z ∈ finiteChartEvent x.primary c n j from h).and
        (hz n)).exists
      exact hj'.1 hj
    · exact (hz n).mono fun j hj => hj.2 h
  · have hp := P599.marked_of_surface κ x hb.1
    have hcut := P599.Cut.cut_eq h1 h2 hb c _ hm (by
      filter_upwards [hAl κ Ω x.primary hp,hBl κ Ω x.primary hp] with z hz hz'
      exact hz.prodMk_nhds hz')
    filter_upwards [hcut,ae_all_iff.2 fun b => ae_all_iff.2 fun r => hWe b r κ Ω x hb.1,
      ae_all_iff.2 fun b => hUe b κ Ω x hb.1,ae_all_iff.2 fun i => hUe' i κ Ω x hb.1] with z hz hz1 hz2 hz3
    refine ⟨hz,fun b => ⟨funext fun r => hz1 b r,fun K hK => ?_⟩⟩
    rw [protects_marks x c b K hK z,hz2 b]
    simp only [hz3]

/-- The repaired text of `P701.Gap2` from the six pieces. -/
theorem universalReaders_of (g1 : Axes) (g2 : Entries) (g3 : Events) (g4 : Cells) (g5 : Parts) (g6 : Outside) (g7 : Pieces)
    (h1 : I01.ChartCutBorel) (h2 : I01.BlockReadoutBorel) : UniversalReaders := by
  choose S C W D hB hR using readers_of_chart g1 g2 g3 g4 g5 g6 g7 h1 h2
  exact ⟨⟨S,C,W,D⟩,hB,fun κ Ω _ x T F L hb c hc _ => hR c hc κ Ω x T F L hb⟩

end CriticalFK.P1621
