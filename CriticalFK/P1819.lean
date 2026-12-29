import CriticalFK.P1819Axes
import CriticalFK.P1819Kind
import CriticalFK.P1621Plan

/-! P1819: `P1621.Gap1`. One Borel function of the view gives the axes of the limit cut, for two given surfaces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1819
open S08 I01 P1153 P1159 P1651 P1160

/-- The axes of one surface with blocks. -/
theorem read_one (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind}
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hb : IsSurfaceBlocks κ x T F L) (c : FiniteChartCode)
    {B : Set S12.PrimaryInput} (hB : ∀ᵐ ω ∂x.primary.law, (x.primary.limit ω).tree ∈ B)
    {Φ : S12.PrimaryInput × MosaicMarks → ChartScales} (hΦ : Measurable Φ) (h : ∀ q : Data, Sound c B x.primary.scale q →
      Tendsto (fun j => finiteScales c (q.1 j) (x.primary.scale j) q.2.2) atTop (𝓝 (Φ q.2))) :
    ∀ᵐ z ∂allChartMeasure x.primary c, (L.cut c z).1 = Φ ((x.primary.limit z.1).tree, z.2) := by
  refine axes_eq hb c Φ hΦ fun bound => ?_
  have hS := (hb.2.2.2.2.2.1.2.2 c bound).1
  have hm : ∀ᵐ z ∂limitChartMeasure x.primary c bound, z ∈ stableChartEvent x.primary c bound := ae_restrict_mem₀ hS
  filter_upwards [sound_ae h1 h3 hb.1 c hB bound, hm] with z a1 a2
  exact h (dataAt x z) (a1 a2)

/-- **`P1621.Gap1`: the axes of the limit cut are read from tree and marks, by one Borel function for two surfaces.** -/
theorem Gap1_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1621.Gap1 := by
  intro c _ κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy _
  have px := (P589.surface_core κ x hx.1).1
  have py := (P589.surface_core κ' y hy.1).1
  obtain ⟨B, hB, hg, bx, bY⟩ := tree_set (tree_measurable hx.1) (tree_measurable hy.1) (kind_ae h1 h3 hx.1).1 (kind_ae h1 h3 hy.1).1
  obtain ⟨Φ, hΦ, a, b⟩ := reader_two c (labels_ring hx.1).1 (labels_ring hy.1).1 hB hg
  exact ⟨fun v => Φ (P1621.treeOf v), hΦ.comp P1621.treeOf_measurable, read_one h1 h3 hx c bx hΦ a, read_one h1 h3 hy c bY hΦ b⟩

end CriticalFK.P1819
#print axioms CriticalFK.P1819.Gap1_of
