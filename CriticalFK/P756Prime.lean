import CriticalFK.P471PrefixClock
import CriticalFK.S07DefsCanonical

/-! The incoming root of a cut disk is the same for two branches with a common prefix. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P756
open S05 P471

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

/-- One direction of the comparison of the two filters of incoming values. -/
theorem prime_filter_le (H : CommonPrefix d d' g g' S) {c c' : PinchDisk S05.D}
    (hc : c.time ≤ S) (ht : c'.time = H.time c.time) (hr : c'.root = c.root)
    (hch : c'.chart = c.chart) :
    map (fun s => primePreimage c.chart (parentTrace d g s)) (𝓝[incomingTimes d g c] c.time) ≤
      map (fun s => primePreimage c'.chart (parentTrace d' g' s))
        (𝓝[incomingTimes d' g' c'] c'.time) := by
  have hsub : incomingTimes d g c ⊆ Icc 0 S := fun s hs => ⟨zero_le, hs.1.le.trans hc⟩
  have h1 : Tendsto H.time (𝓝[incomingTimes d g c] c.time)
      (𝓝[incomingTimes d' g' c'] c'.time) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [ht]
      exact ((H.cont _ ⟨zero_le, hc⟩).mono hsub).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨ht ▸ H.mono (hsub hs) ⟨zero_le, hc⟩ hs.1, ?_, ?_⟩
      · rw [H.trace s (hsub hs).2, hr]; exact hs.2.1
      · rw [H.trace s (hsub hs).2, hch]; exact hs.2.2
  have h2 : map (fun s => primePreimage c.chart (parentTrace d g s))
      (𝓝[incomingTimes d g c] c.time) =
      map (fun s => primePreimage c'.chart (parentTrace d' g' s))
        (map H.time (𝓝[incomingTimes d g c] c.time)) := by
    rw [Filter.map_map]
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp, H.trace s (hsub hs).2, hch]
  rw [h2]
  exact map_mono h1

theorem prime_eq (H : CommonPrefix d d' g g' S) {c c' : PinchDisk S05.D}
    (hc : c.time ≤ S) (ht : c'.time = H.time c.time) (hr : c'.root = c.root)
    (hch : c'.chart = c.chart) : incomingPrime d' g' c' = incomingPrime d g c := by
  obtain ⟨K, hl, -⟩ := H.inverse
  have h2 := prime_filter_le K (c := c') (c' := c) (ht ▸ H.le_time hc)
    (by rw [ht, hl _ hc]) hr.symm hch.symm
  unfold incomingPrime limUnder
  rw [h2.antisymm (prime_filter_le H hc ht hr hch)]

/-- The whole pinch-marked disk, and the quantum time, agree. -/
theorem child_eq (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hg : P100.Fair g) (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    {n : ℕ} {c : PinchDisk S05.D} (hcut : rawCut 2 d g n = some c) (hc : c.time ≤ S) :
    ∃ c', rawCut 2 d' g' n = some c' ∧
      (pinchChild 2 d' g' c').disk = (pinchChild 2 d g c).disk ∧
      (pinchChild 2 d' g' c').time = (pinchChild 2 d g c).time := by
  obtain ⟨c', h', ht, -, hdk, hr, hch⟩ := H.raw hd hg hf hcut hc
  refine ⟨c', h', ?_, ?_⟩
  · change (c'.disk.1, incomingPrime d' g' c') = (c.disk.1, incomingPrime d g c)
    rw [hdk, prime_eq H hc ht hr hch]
  · change (quantumClock 2 d' g' c'.time).toNNReal = (quantumClock 2 d g c.time).toNNReal
    rw [ht, ← hclock _ hc]

#print axioms child_eq
end CriticalFK.P756
