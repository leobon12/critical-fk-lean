import CriticalFK.P1162Scale
import CriticalFK.P594Plan

/-! P1162: `P594.Gap6` for all charts which leave a reservoir, and what follows for the readers. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1162
open I01 P594

/-- What `P594.PairBlockReaders` says about one chart and one block. -/
def BlockReader {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (L : BlockLimits Ω) (N : BlockLimits Ω') (c : FiniteChartCode)
    (b : Fin c.blocks) (unit : Prop) : Prop :=
  Measurable (scaleParameter c b) ∧ ∃ g : BlockPayload × (ℕ → EntryMode) → TreeArray,
    Measurable g ∧
    (∀ᵐ z ∂allChartMeasure x.primary c, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1 ∧
      g ((L.actual c b z).2,(L.cut c z).2.1 (some b)) = (L.cut c z).2.2 (some b)) ∧
    (unit → ∀ᵐ z ∂allChartMeasure y.primary c,
      (N.actual c b z).1 = scaleParameter c b (N.cut c z).1 ∧
      g ((N.actual c b z).2,(N.cut c z).2.1 (some b)) = (N.cut c z).2.2 (some b))

/-- `P594.PairBlockReaders`, where the clause about the maps with n edges is asked only for
charts with a reservoir, as in `P7_19_actual` and everything after it. -/
def PairBlockReadersRes : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable → ∀ b : Fin c.blocks,
      BlockReader x y L N c b c.HasReservoir

/-- What is left of `P594.Gap6`: charts in which every sweep and every terminal lies in a block. -/
def NoReservoirReaders : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale → ∀ c : FiniteChartCode, c.Separable → ¬ c.HasReservoir →
      ∀ b : Fin c.blocks, BlockReader x y L N c b True

/-- The readers of random size exist at every chart, and work with n edges at every chart with
a reservoir. -/
theorem PairBlockReadersRes_core (hread : BlockReadoutBorel) (hb : HoleBorel) (hf : FreshHole)
    (hl : HoleLimits) (he : HoleExists) (hz : SizeLimits) (hR : S13.U7_4_reservoir)
    (hp : I01.ScaleParameterActual) (hg : I01.L7_15_projector_exists_actual) :
    PairBlockReadersRes := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs c hc b
  obtain ⟨hm, hpx⟩ := hp Ω x.primary F L (extraction_of hx) c hc
  refine ⟨hm b, ?_⟩
  by_cases hres : c.HasReservoir
  · obtain ⟨g, g1, g2, g3⟩ := project_both
      (fun bound => local_ac hb hf hl he hz hR hx hy hs hc (noOverlap c) hres bound) hx hy hc hg b
    refine ⟨g, g1, ?_, fun _ => ?_⟩
    · filter_upwards [hpx, g2] with z h1 h2 using ⟨h1 b, h2⟩
    · filter_upwards [scale_unit hread hb hf hl he hz hR hp hx hy hs hc (noOverlap c) hres b, g3]
        with z h1 h2 using ⟨h1, h2⟩
  · choose g g1 g2 using fun i => hg Ω x.primary F L (extraction_of hx) c hc b i
    refine ⟨fun v i => g i v, measurable_pi_iff.2 g1, ?_, fun h => absurd h hres⟩
    filter_upwards [hpx, ae_all_iff.2 g2] with z h1 h2 using ⟨h1 b, funext h2⟩

/-- With the corrected text this is `P594.Gap6`. -/
theorem Gap6_of_res (h : PairBlockReadersRes) : CriticalFK.P594.Gap6 := h

/-! The readers for the users. -/

/-- `I01.IsChartReaders` for the charts with a reservoir. -/
def IsReservoirReaders {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (L : BlockLimits Ω)
    (R : ChartReaders) : Prop :=
  ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → (∀ b, Measurable (scaleParameter c b)) ∧
    (∀ b, Measurable (R.project c b)) ∧ Measurable (R.reconstruct c) ∧ Measurable (R.read c) ∧
    ∀ bound, ∀ᵐ z ∂limitChartMeasure p c bound,
      let trees := fun b => (L.cut c z).2.2 (some b)
      let input := ((p.limit z.1).tree, (L.cut c z).1)
      (∀ b, (L.actual c b z).1 = scaleParameter c b (L.cut c z).1) ∧
      (∀ b, R.project c b ((L.actual c b z).2, (L.cut c z).2.1 (some b)) = trees b) ∧
      R.reconstruct c (outsideOf c (L.cut c z), trees) = input ∧
      R.read c input = (outsideOf c (L.cut c z), trees)

/-- `I01.UnitReaders`, with n edges only on charts with a reservoir. -/
def UnitReadersRes : Prop :=
  ∀ (n : ℕ → ℕ) (Ω Ω' : Type) [MeasurableSpace Ω] [MeasurableSpace Ω'] (x : RawSurfaceData Ω)
    (y : RawSurfaceData Ω') (T T' : CostUnits) (F : LocalReaders) (L : BlockLimits Ω)
    (N : BlockLimits Ω'), IsSurfaceBlocks .free x T F L → IsSurfaceBlocks (.unit n) y T' F N →
    x.primary.scale = y.primary.scale →
    ∃ R, IsChartReaders x.primary L R ∧ IsReservoirReaders y.primary N R

theorem UnitReadersRes_of (h1 : PairBlockReadersRes) (h2 : PairReconstruct) (h3 : PairRead) :
    UnitReadersRes := by
  intro n Ω Ω' _ _ x y T T' F L N hx hy hs
  have a1 : ∀ (c : FiniteChartCode) (b : Fin c.blocks),
      ∃ g : BlockPayload × (ℕ → EntryMode) → TreeArray, c.Separable → _ := fun c b => by
    by_cases hc : c.Separable
    · obtain ⟨hm, g, hg⟩ := h1 n Ω Ω' x y T T' F L N hx hy hs c hc b
      exact ⟨g, fun _ => And.intro hm hg⟩
    · exact ⟨fun _ _ => S12.emptyPrimary, fun h => absurd h hc⟩
  have a2 : ∀ c : FiniteChartCode, ∃ g : OutsideData × (Fin c.blocks → TreeArray) → ChartInput,
      c.Separable → _ := fun c => by
    by_cases hc : c.Separable
    · obtain ⟨g, hg⟩ := h2 n Ω Ω' x y T T' F L N hx hy hs c hc
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun v => (S12.emptyPrimary, v.1.1), fun h => absurd h hc⟩
  have a3 : ∀ c : FiniteChartCode, ∃ g : ChartInput → OutsideData × (Fin c.blocks → TreeArray),
      c.Separable → _ := fun c => by
    by_cases hc : c.Separable
    · obtain ⟨g, hg⟩ := h3 n Ω Ω' x y T T' F L N hx hy hs c hc
      exact ⟨g, fun _ => hg⟩
    · exact ⟨fun v => ((v.2, fun _ _ => freshMode, fun _ => freshMode,
        fun _ => S12.emptyPrimary), fun _ _ => S12.emptyPrimary), fun h => absurd h hc⟩
  choose g hg using a1
  choose f hf using a2
  choose q hq using a3
  refine ⟨⟨g, f, q⟩, fun c hc => ⟨fun b => (hg c b hc).1, fun b => (hg c b hc).2.1, (hf c hc).1,
    (hq c hc).1, fun k => ?_⟩, fun c hc hr => ⟨fun b => (hg c b hc).1, fun b => (hg c b hc).2.1,
    (hf c hc).1, (hq c hc).1, fun k => ?_⟩⟩
  · filter_upwards [ae_all_iff.2 fun b => (ae_allCharts _ c _).1 (hg c b hc).2.2.1 k,
      (ae_allCharts _ c _).1 (hf c hc).2.1 k, (ae_allCharts _ c _).1 (hq c hc).2.1 k] with z z1 z2 z3
    exact ⟨fun b => (z1 b).1, fun b => (z1 b).2, z2, z3⟩
  · filter_upwards [ae_all_iff.2 fun b => (ae_allCharts _ c _).1 ((hg c b hc).2.2.2 hr) k,
      (ae_allCharts _ c _).1 (hf c hc).2.2 k, (ae_allCharts _ c _).1 (hq c hc).2.2 k] with z z1 z2 z3
    exact ⟨fun b => (z1 b).1, fun b => (z1 b).2, z2, z3⟩

end CriticalFK.P1162

#print axioms CriticalFK.P1162.PairBlockReadersRes_core
#print axioms CriticalFK.P1162.Gap6_of_res
#print axioms CriticalFK.P1162.UnitReadersRes_of
