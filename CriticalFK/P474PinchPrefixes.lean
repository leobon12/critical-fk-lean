import CriticalFK.P474ClockPrefixes

/-! Incoming accesses of corresponding cuts on a common geometric prefix. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P474
open S07

theorem raw_root {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {n : ℕ} {ch : S05.PinchDisk S05.D} (hn : S05.rawCut γ d g n = some ch) :
    ch.root = S05.parentTrace d g ch.time := by
  obtain ⟨_, _, rfl⟩ := P100.raw_iff.1 hn
  rfl

theorem raw_disk {γ : ℝ} {d : S05.MarkedD} {g : S05.Geometry}
    {n : ℕ} {ch : S05.PinchDisk S05.D} (hn : S05.rawCut γ d g n = some ch) :
    ch.disk.1 = S05.pulledDisk γ d.1.1 ch.chart := by
  obtain ⟨_, _, rfl⟩ := P100.raw_iff.1 hn
  rfl

namespace ClockPrefix
variable {d e : S05.MarkedD} {g h : S05.Geometry}
  {s : ℝ≥0} {φ : ℝ≥0 → ℝ≥0} (H : ClockPrefix d e g h s φ)
include H

theorem incoming_tendsto {ch ch' : S05.PinchDisk S05.D}
    (hs : ch.time ≤ s) (et : ch'.time = φ ch.time)
    (ec : ch'.chart = ch.chart) (er : ch'.root = ch.root) :
    Tendsto φ (𝓝[S05.incomingTimes d g ch] ch.time)
      (𝓝[S05.incomingTimes e h ch'] ch'.time) := by
  apply tendsto_nhdsWithin_iff.2
  constructor
  · rw [et]
    exact (H.cont ch.time ⟨zero_le, hs⟩).mono
      (fun r hr => ⟨zero_le, hr.1.le.trans hs⟩)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    change φ r < ch'.time ∧ S05.parentTrace e h (φ r) ≠ ch'.root ∧
      ∃! q, q ∈ S04.boundaryCircle ∧ ch'.chart q = S05.parentTrace e h (φ r)
    rw [et, ec, er, H.trace r (hr.1.le.trans hs)]
    exact ⟨H.mono ⟨zero_le, hr.1.le.trans hs⟩ ⟨zero_le, hs⟩ hr.1, hr.2⟩

theorem incomingPrime_eq {γ : ℝ} {n : ℕ} {ch ch' : S05.PinchDisk S05.D}
    (hg0 : g.full 0 = 0) (hh0 : h.full 0 = 0)
    (hn : S05.rawCut γ d g n = some ch) (hn' : S05.rawCut γ e h n = some ch')
    (hs : ch.time ≤ s) (et : ch'.time = φ ch.time) (ec : ch'.chart = ch.chart) :
    S05.incomingPrime d g ch = S05.incomingPrime e h ch' := by
  have er : ch'.root = ch.root := by
    rw [raw_root hn', et, H.trace _ hs, ← raw_root hn]
  have h1 := P112.pinch_run H.marks H.tame hg0 hn
  have h2 := P112.pinch_run H.marks' H.tame' hh0 hn'
  haveI := h1.1
  have hh := h2.2.1.comp (H.incoming_tendsto hs et ec er)
  have he : (fun r => S05.primePreimage ch'.chart (S05.parentTrace e h (φ r))) =ᶠ[
      𝓝[S05.incomingTimes d g ch] ch.time]
      (fun r => S05.primePreimage ch.chart (S05.parentTrace d g r)) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [ec, H.trace r (hr.1.le.trans hs)]
  exact tendsto_nhds_unique h1.2.1 (hh.congr' he)

/-- The actual disk state, incoming root, perimeter, and sign agree. The side
orientation is a further obligation, and is not included here. -/
theorem pinch_values {γ : ℝ} {n : ℕ} {ch : S05.PinchDisk S05.D}
    (hg0 : g.full 0 = 0) (hh0 : h.full 0 = 0)
    (hn : S05.rawCut γ d g n = some ch) (hs : ch.time ≤ s) :
    ∃ ch', S05.rawCut γ e h n = some ch' ∧ ch'.time = φ ch.time ∧
      ch'.chart = ch.chart ∧ ch'.disk.1 = ch.disk.1 ∧ ch'.root = ch.root ∧
      S05.incomingPrime e h ch' = S05.incomingPrime d g ch ∧
      ch'.perimeter = ch.perimeter ∧ ch'.positive = ch.positive := by
  obtain ⟨ch', hn', et, ec, el, ep⟩ := H.raw_values hn hs
  refine ⟨ch', hn', et, ec, ?_, ?_, ?_, el, ep⟩
  · rw [raw_disk hn', raw_disk hn, ← H.disk, ec]
  · rw [raw_root hn', et, H.trace _ hs, ← raw_root hn]
  · exact (H.incomingPrime_eq hg0 hh0 hn hn' hs et ec).symm

end ClockPrefix
end CriticalFK.P474
