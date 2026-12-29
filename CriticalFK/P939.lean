import CriticalFK.P939Rims
import CriticalFK.P616Plan

/-! P939: the outsides converge, `CriticalFK.P616.Gap6`. -/

set_option autoImplicit false
noncomputable section
open Set Metric Filter Topology IGBlueprint MoT
namespace CriticalFK.P939
open S49 P616
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

theorem Gap6_of : CriticalFK.P616.Gap6 := by
  intro y L p O I H hs hU K c x M O' I' hK hj
  have hp : pole ∉ L.trace := by
    intro hp
    obtain ⟨z, -, he⟩ := H.sub hp
    exact OnePoint.coe_ne_infty z he
  obtain ⟨a, ha, -, hf, hl, -⟩ := H.outer
  choose a' hb _ hf' hl' _ using fun j => (hj j).2.2.2.outer
  have S := fun j => (hj j).1
  have h0 : O.1 = 0 := (pair_of H (hj 0).2.2.2 (S 0).scale.1 (hj 0).2.2.1 ha (hb 0)).1
  have hP := fun j => (pair_of H (hj j).2.2.2 (S j).scale.1 (hj j).2.2.1 ha (hb j)).2
  have hr := rad_tendsto S hK hP
  rw [h0, norm_zero] at hl
  refine ⟨?_, tendsto_zero_iff_norm_tendsto_zero.2 hr, loops_tend S hK hP hU hs (fun j => (hj j).2.1) hl hl', fun n φ hn => ?_⟩
  · obtain ⟨R, -, hR⟩ := loop_bounded hp
    filter_upwards [exp_large hK R] with j h1
    exact inside_same H (hj j).2.2.2 (S j) (hj j).2.2.1 (hR.trans (disk_mono h1.le))
  · have e : O.2.1 n = chg 2 (ringWin (radius n)) a y.1 := by
      rw [hf, rimFields]; exact ite_eq_left (by rw [h0, norm_zero]; exact hn.le)
    rw [e]
    refine (fields_tend S hK hP hn φ).congr' ?_
    filter_upwards [hr.eventually (gt_mem_nhds hn)] with j h1
    rw [hf' j, rimFields]
    exact congrArg (fun k : Fld (ringWin (radius n)) => k φ) (ite_eq_left h1.le).symm

end CriticalFK.P939
