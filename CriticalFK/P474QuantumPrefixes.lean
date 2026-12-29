import CriticalFK.P474PinchPrefixes
import CriticalFK.P474Late

/-! Common cut disks at quantum times on a common raw prefix. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S05 S07

theorem raw_time_le_complete {d : MarkedD} {g : Geometry}
    (hk : DyadicKey d g) (hm : MatchedJumps (cutReadout 2 (d, g)))
    {n : ℕ} {ch : PinchDisk S05.D} (hn : rawCut 2 d g n = some ch) :
    ch.time ≤ completeAt 2 d g (pinchChild 2 d g ch).time := by
  have ho : (cutReadout 2 (d, g)).exploration.offspring n =
      some (pinchChild 2 d g ch) := by
    change (rawCut 2 d g n).map _ = _
    rw [hn]; rfl
  obtain ⟨a, -, hj, -⟩ := hm.1 n _ ho
  have hp : 0 < quantumClock 2 d g ch.time := Real.toNNReal_pos.1 hj.1
  exact dyadic_raw_le_complete hk hp rfl hj.2.1

namespace ClockPrefix
variable {d e : MarkedD} {g h : Geometry}
  {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (H : ClockPrefix d e g h s φ)
include H

theorem offspring_values (hg0 : g.full 0 = 0) (hh0 : h.full 0 = 0)
    (hk : DyadicKey d g) (hm : MatchedJumps (cutReadout 2 (d, g)))
    {n : ℕ} {ch : PinchDisk S05.D}
    (hn : (cutReadout 2 (d, g)).exploration.offspring n = some ch)
    (hs : completeAt 2 d g ch.time ≤ s) :
    ∃ ch', (cutReadout 2 (e, h)).exploration.offspring n = some ch' ∧
      ch'.time = ch.time ∧ ch'.chart = ch.chart ∧ ch'.disk = ch.disk ∧
      ch'.root = ch.root ∧ ch'.perimeter = ch.perimeter ∧ ch'.positive = ch.positive := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some ch at hn
  obtain ⟨ch₀, hn₀, rfl⟩ := Option.map_eq_some_iff.1 hn
  have hraw := (raw_time_le_complete hk hm hn₀).trans hs
  obtain ⟨ch', hn', et, ec, ed, er, ei, el, ep⟩ := H.pinch_values hg0 hh0 hn₀ hraw
  refine ⟨pinchChild 2 e h ch', ?_, ?_, ec, ?_, er, el, ep⟩
  · change (rawCut 2 e h n).map _ = _
    rw [hn']; rfl
  · change (S05.quantumClock 2 e h ch'.time).toNNReal = _
    rw [et, ← H.clocks 2 hraw]; rfl
  · exact Prod.ext ed ei

end ClockPrefix
end CriticalFK.P474
