import CriticalFK.P1629Room
import CriticalFK.P1629Unit
import CriticalFK.P596Plan

/-! P1629: `P596.Gap2` (charts which compile, absorb and have a free piece, for the maps with exactly n edges) from the
finite compiler. The compiler is used for smaller buffers; the free piece lies in the room which this leaves. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1629
open I01

theorem Gap2_of (h : CriticalFK.I01.FiniteChartCompilation) : CriticalFK.P596.Gap2 := by
  intro n Ω _ p hp hm B b hb hroom
  obtain ⟨U, hU, hne, hsub⟩ := exists_free b hroom
  filter_upwards [h Ω p (Or.inr ⟨n, hp⟩) hm B _ (shrink_separated hb isClosed_closure hsub), room_unit hp] with ω h1 h2 hc
  refine add_reservoir (R := fun c => c.Compilable ∧ P879.Absorbs c) h2 hU hne ?_
  obtain ⟨k, E, hE, hpos, hk⟩ := h1 (shrink_clean hc)
  exact ⟨k, E, hE, hpos, fun m hE' => let ⟨c, h1, h2, h3⟩ := hk m hE'; ⟨c, ⟨h1, h2⟩, h3⟩⟩

/-- Lemma 7.20, products: one piece for exactly n edges is left. -/
theorem L7_20_product_actual_plan (g1 : CriticalFK.I01.FiniteChartCompilation) (g3 : CriticalFK.P596.Gap3)
    (h1 : CriticalFK.I01.ChartsFromInput) (h2 : CriticalFK.I01.E7_2_embedded_actual)
    (h3 : CriticalFK.I01.L7_20_readout_actual) (h4 : CriticalFK.I01.SurfaceBlockExtractionExists)
    (h5 : CriticalFK.I01.U7_11a) (h6 : CriticalFK.I01.U7_11a_first) : CriticalFK.I01.L7_20_product_actual :=
  P596.L7_20_product_actual_plan g1 (Gap2_of g1) g3 h1 h2 h3 h4 h5 h6

#print axioms Gap2_of
#print axioms L7_20_product_actual_plan
end CriticalFK.P1629
