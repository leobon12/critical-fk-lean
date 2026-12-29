import CriticalFK.P866Plan
import CriticalFK.P1300Repair

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P866
open I01

def Installed : Prop := ∀ (x : PalmSample) (p : MosaicPiece x), P1300.inputs p = p.inputs

theorem startSafe_of (hI : Installed) (c : FiniteChartCode) : StartSafe c := by
  intro q hq x P m hx a ha hf
  obtain ⟨g, -, -, ht, -⟩ := row_origin hq hx
  obtain ⟨hk, -⟩ := port_kind ht
  obtain ⟨d, hd, hdf⟩ := Option.map_eq_some_iff.mp hf
  have hp : (finiteMosaicPieces x P c.key.requests m)[q.consumer.1]? =
      some (readMosaicPiece x P (mosaicRequests c.key.requests) m q.consumer.1 (.terminal a .start)) := by
    have ha' : (mosaicRequests c.key.requests)[q.consumer.1]? = some (.terminal a .start) := ha
    simp [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, ha']
  have hin : (readMosaicPiece x P (mosaicRequests c.key.requests) m q.consumer.1
      (.terminal a .start)).inputs = [(rim x a).zipIdx] := by
    rw [← hI]
    refine (P1300.inputs_fresh _ (a := a) (t := .start) rfl ⟨rfl, ?_⟩
      (w := ⟨d.disk, frameAt d.disk.boundary d.sourceIndex
        (d.disk.boundary.idxOf ((d.target x.2.1).getD d.active))⟩) ?_).trans ?_
    · change ((mosaicCaller x a).map (·.fresh)).getD false = true
      rw [hd]; exact hdf
    · change mosaicState x a 0 = _
      simp [mosaicState, hd]
    · simp [rim, hd]
  simp only [chartInterface, hp, hk, hin]
  rcases h : q.consumer.2.2 with _ | n <;> simp

/-- Gap1 after the change. -/
theorem Gap1_of_installed (hI : Installed) : Gap1 := by
  intro Ω _ p _ _ B b _
  exact .of_forall fun ω h => P550.SupportedCharts.mono p b ω h fun c hc => ⟨hc, startSafe_of hI c⟩

#print axioms Gap1_of_installed
end CriticalFK.P866
