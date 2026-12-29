import CriticalFK.P1621Plan
import CriticalFK.P1694Read

/-! P1820: the limit tree and the axes give the whole cut, by one Borel function for two surfaces (`P1621.Gap2`, `PairRest`).
As in `P1694.PairRead_of`: almost every limit tree lies in the Borel set `properSet`, and there the cut is determined. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1820
open I01 P1163 P560

theorem PairRest_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) : CriticalFK.P1621.PairRest := by
  intro c hc κ κ' Ω Ω' _ _ x y T T' F F' L N hx hy
  obtain ⟨R, mR, r1, r2⟩ := reached (P1621.kind_of_surface hx.1) hx.2.2.2.1 hx.2.2.2.2.2.1 P967.cut_borel P967.readout_borel
    k1 k2 (P1691.Gap2_of k1 k2) (P1692.Gap3_of k1 k2 P560.Gap1_of_shared) hc
  obtain ⟨R', mR', r1', r2'⟩ := reached (P1621.kind_of_surface hy.1) hy.2.2.2.1 hy.2.2.2.2.2.1 P967.cut_borel P967.readout_borel
    k1 k2 (P1691.Gap2_of k1 k2) (P1692.Gap3_of k1 k2 P560.Gap1_of_shared) hc
  obtain ⟨g, mg, hg⟩ := P1694.read_proper hc (mR.union mR') fun v hv => hv.elim (r1 v) (r1' v)
  refine ⟨fun u => unpackCut c (g u), (measurable_unpackCut c).comp mg, ?_, ?_⟩
  · filter_upwards [r2, P1694.proper_charts k1 k2 (P1621.kind_of_surface hx.1) L c] with s hs h
    exact (congrArg (unpackCut c) (hg _ (Or.inl hs) h)).trans (unpackCut_packCut c _)
  · filter_upwards [r2', P1694.proper_charts k1 k2 (P1621.kind_of_surface hy.1) N c] with s hs h
    exact (congrArg (unpackCut c) (hg _ (Or.inr hs) h)).trans (unpackCut_packCut c _)

theorem Gap2_of (k1 : CriticalFK.S48.TreeExists) (k2 : CriticalFK.S48.FanTheorem) : CriticalFK.P1621.Gap2 := PairRest_of k1 k2

end CriticalFK.P1820
#print axioms CriticalFK.P1820.Gap2_of
