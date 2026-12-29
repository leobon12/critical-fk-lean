import CriticalFK.S49Statements2
import CriticalFK.P612RimFields
import CriticalFK.P612RimLoops

/-! P612: the outside of a compact loop hole is identical in the two canonical disk charts. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
namespace CriticalFK.P612
open S49 ST3

theorem E2_ring_of : S49.E2_ring := by
  intro x y K K' ξ ξ' w w' φ Hh Hk hx hy hxh hyh hc hs hc' hs' hw hw' M
    L L' p p' O O' I I' hfr hfr' hp hp' H H'
  obtain ⟨a, ha, -, hqa, hfields, hloops⟩ := P613.closed_outer H
  obtain ⟨b, hb, hbi, hqb, hfields', hloops'⟩ := P613.closed_outer H'
  obtain ⟨hq, he⟩ := disk_rim_geometry Hh Hk hc hs hc' hs' hw hw' M
    H.simple H.sub H.around H'.simple H'.sub H'.around hfr hfr' hp hp' ha hb hbi hqa hqb
  rw [← hq] at hb hloops'
  apply Prod.ext hq
  apply Prod.ext
  · rw [hfields, hfields', ← hq]
    exact rimFields_disk_compare M.surf (hs (interior_subset hw)) (hs' (interior_subset hw'))
      ha.toRingChart hb.toRingChart
      (fun _ hz => rootH_outside_mem hc hs hw H.simple H.sub H.around hfr hz) he
  · exact rimLoops_disk_compare Hh Hk hx hy hxh hyh hc hs hc' hs' hw hw' M
      H.simple H.sub H.around H'.simple H'.sub H'.around hfr hfr' ha.toRingChart hb.toRingChart hloops hloops' he

end CriticalFK.P612
