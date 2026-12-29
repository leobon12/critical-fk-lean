import CriticalFK.P754Side
import CriticalFK.P754Agree
import CriticalFK.P471LocalLengths

/-! P754, part 4: a common prefix makes the two critical branches agree; the lengths are the completed lengths up to the end. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S05 S44 P471
open S07 (cutReadout branchPath)

variable {d d' : MarkedD} {g g' : Geometry} {S T : ℝ≥0}

theorem cut_forward (H : CommonPrefix d d' g g' S) (h : Real d g) (h' : Real d' g') (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hm : Monotone (quantumClock 2 d g)) (hT : (T : ℝ) < quantumClock 2 d g S) (n : ℕ) (c : PinchDisk S05.D)
    (hc : (cutReadout 2 (d, g)).exploration.offspring n = some c) (hcT : c.time ≤ T) :
    ∃ c', (cutReadout 2 (d', g')).exploration.offspring n = some c' ∧ SameCut c c' := by
  change (rawCut 2 d g n).map (pinchChild 2 d g) = some c at hc
  obtain ⟨c₀, hc₀, rfl⟩ := Option.map_eq_some_iff.1 hc
  have h1 : quantumClock 2 d g c₀.time ≤ T := Real.toNNReal_le_iff_le_coe.1 hcT
  have hlt : c₀.time < S := lt_of_not_ge fun hle => (h1.trans_lt hT).not_ge (hm hle)
  obtain ⟨c', hc', ht, hl, hs, hp⟩ := carry H h h' hf hc₀ hlt
  refine ⟨pinchChild 2 d' g' c', ?_, ?_, hs, hp, hl⟩
  · show (rawCut 2 d' g' n).map _ = _
    rw [hc']; rfl
  · show (quantumClock 2 d' g' c'.time).toNNReal = (quantumClock 2 d g c₀.time).toNNReal
    rw [ht, ← hclock _ hlt.le]

theorem agree_of_prefix (H : CommonPrefix d d' g g' S) (h : Real d g) (h' : Real d' g') (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (hm : Monotone (quantumClock 2 d g)) (hm' : Monotone (quantumClock 2 d' g'))
    (hT : (T : ℝ) < quantumClock 2 d g S)
    (hshift : ∃ q : ℝ × ℝ, ∀ t ≤ T, (pinchRun 2 d' g').lengths.val t = (pinchRun 2 d g).lengths.val t + q) :
    Agree (cutReadout 2 (d, g)) (cutReadout 2 (d', g')) T := by
  refine ⟨lt_of_lt_of_le (ENNReal.coe_lt_ofReal.2 hT) (le_iSup (fun r => ENNReal.ofReal (quantumClock 2 d g r)) S),
    H.before_lifetime hclock hT, hshift, cut_forward H h h' hf hclock hm hT, fun n c' hc' hcT => ?_⟩
  obtain ⟨K, -, hr⟩ := H.inverse
  have hK : ∀ r ≤ H.time S, quantumClock 2 d' g' r = quantumClock 2 d g (K.time r) := fun r hr' => by
    rw [hclock _ (hr r hr').1, (hr r hr').2]
  obtain ⟨c, hc, e⟩ := cut_forward K h' h hf.symm hK hm' (by rw [← hclock S le_rfl]; exact hT) n c' hc' hcT
  exact ⟨c, hc, e.time.symm, e.side.symm, e.positive.symm, e.perimeter.symm⟩

/-- **The stored path is not the fallback**, when the completed lengths are càdlàg before the end and tend to 0 there. -/
theorem lengths_eq (hfin : duration 2 d g < ⊤)
    (hlocal : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 d g → ∃ f : LengthPath, ∀ t ≤ T, f.val t = completedLengths (d, g) t)
    (hae : ∀ᵐ r : ℝ, 0 < r → (r.toNNReal : ℝ≥0∞) < duration 2 d g →
      completedLengths (d, g) r.toNNReal = splitAt 2 d g (completeAt 2 d g r.toNNReal))
    (hend : Tendsto (completedLengths (d, g)) (𝓝[<] (duration 2 d g).toNNReal) (𝓝 0))
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) < duration 2 d g) :
    (pinchRun 2 d g).lengths.val t = completedLengths (d, g) t := by
  rw [stored_eq_completed hfin hlocal hae hend t]
  exact ite_eq_left ht

#print axioms agree_of_prefix
#print axioms lengths_eq
end CriticalFK.P754
