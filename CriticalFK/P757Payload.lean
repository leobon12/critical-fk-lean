import CriticalFK.P471PrefixInverse
import CriticalFK.P471CompletedShift
import CriticalFK.P470Path
import CriticalFK.P184Time

/-! P757: before the end of a common prefix the pinch-marked disk of a selected jump is the same for the two branches, as an element of the space of
disks (after `P756Prime` for the incoming prime end); the side of the cut is read from the jump of the lengths. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P757
open S05 P471
open S07 (MatchedJumps CornerRegular branchPath cutReadout toBool IsJump sideJump CriticalBranch)

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

/-- One direction of the comparison of the two filters of incoming values. -/
theorem prime_filter_le (H : CommonPrefix d d' g g' S) {c c' : PinchDisk S05.D}
    (hc : c.time ≤ S) (ht : c'.time = H.time c.time) (hr : c'.root = c.root) (hch : c'.chart = c.chart) :
    map (fun s => primePreimage c.chart (parentTrace d g s)) (𝓝[incomingTimes d g c] c.time) ≤
      map (fun s => primePreimage c'.chart (parentTrace d' g' s)) (𝓝[incomingTimes d' g' c'] c'.time) := by
  have hsub : incomingTimes d g c ⊆ Icc 0 S := fun s hs => ⟨zero_le, hs.1.le.trans hc⟩
  have h1 : Tendsto H.time (𝓝[incomingTimes d g c] c.time) (𝓝[incomingTimes d' g' c'] c'.time) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [ht]; exact ((H.cont _ ⟨zero_le, hc⟩).mono hsub).tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      refine ⟨ht ▸ H.mono (hsub hs) ⟨zero_le, hc⟩ hs.1, ?_, ?_⟩
      · rw [H.trace s (hsub hs).2, hr]; exact hs.2.1
      · rw [H.trace s (hsub hs).2, hch]; exact hs.2.2
  have h2 : map (fun s => primePreimage c.chart (parentTrace d g s)) (𝓝[incomingTimes d g c] c.time) =
      map (fun s => primePreimage c'.chart (parentTrace d' g' s)) (map H.time (𝓝[incomingTimes d g c] c.time)) := by
    rw [Filter.map_map]
    refine Filter.map_congr ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp, H.trace s (hsub hs).2, hch]
  rw [h2]
  exact map_mono h1

theorem prime_eq (H : CommonPrefix d d' g g' S) {c c' : PinchDisk S05.D}
    (hc : c.time ≤ S) (ht : c'.time = H.time c.time) (hr : c'.root = c.root) (hch : c'.chart = c.chart) :
    incomingPrime d' g' c' = incomingPrime d g c := by
  obtain ⟨K, hl, -⟩ := H.inverse
  have h2 := prime_filter_le K (c := c') (c' := c) (ht ▸ H.le_time hc) (by rw [ht, hl _ hc]) hr.symm hch.symm
  unfold incomingPrime limUnder
  rw [h2.antisymm (prime_filter_le H hc ht hr hch)]

/-- The whole pinch-marked disk, and the quantum time, agree. -/
theorem child_eq (H : CommonPrefix d d' g g' S) (hd : P112.Marks d) (hg : P100.Fair g) (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    {n : ℕ} {c : PinchDisk S05.D} (hcut : rawCut 2 d g n = some c) (hc : c.time ≤ S) :
    ∃ c', rawCut 2 d' g' n = some c' ∧ (pinchChild 2 d' g' c').disk = (pinchChild 2 d g c).disk ∧
      (pinchChild 2 d' g' c').time = (pinchChild 2 d g c).time := by
  obtain ⟨c', h', ht, -, hdk, hr, hch⟩ := H.raw hd hg hf hcut hc
  refine ⟨c', h', ?_, ?_⟩
  · change (c'.disk.1, incomingPrime d' g' c') = (c.disk.1, incomingPrime d g c)
    rw [hdk, prime_eq H hc ht hr hch]
  · change (quantumClock 2 d' g' c'.time).toNNReal = (quantumClock 2 d g c.time).toNNReal
    rw [ht, ← hclock _ hc]

/-- A constant shift does not change the jumps. -/
theorem jump_shift {v v' : LengthPath} {T : ℝ≥0} {q : Split} (h : ∀ t ≤ T, v'.val t = v.val t + q) {r : ℝ≥0} (h0 : 0 < r) (hr : r ≤ T) :
    jump v' r = jump v r := by
  have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0⟩
  have hl : S05.pre v' r = S05.pre v r + q := by
    refine leftLim_eq_of_tendsto ?_
    refine ((tendsto_leftLim_of_tendsto (v.2.tendsto_nhdsLT r)).add_const q).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (h s ((le_of_lt hs).trans hr)).symm
  unfold S05.jump
  rw [h r hr, hl]; abel

/-- The cut of a jump is the one with the unique index. -/
theorem cut_of {b : CriticalBranch} (M : MatchedJumps b) {j : ℝ≥0 × S07.Side} (hJ : IsJump (branchPath b) j) {m : ℕ} {c : PinchDisk S05.D}
    (hc : b.exploration.offspring m = some c) (h1 : c.time = j.1) (h2 : c.side = toBool j.2) : cutAt b.exploration j.1 (toBool j.2) = some c := by
  have hex : ∃ n c, b.exploration.offspring n = some c ∧ c.time = j.1 ∧ c.side = toBool j.2 := ⟨m, c, hc, h1, h2⟩
  obtain ⟨k, -, hu⟩ := M.2 j hJ
  have e : Nat.find hex = m := (hu _ (Nat.find_spec hex)).trans (hu m ⟨c, hc, h1, h2⟩).symm
  unfold cutAt
  rw [dite_eq_left hex, e, hc]

theorem jump_iff {b : CriticalBranch} {r : ℝ≥0} (h0 : 0 < r) (hs : Survives b.exploration r) (a : S07.Side) :
    IsJump (branchPath b) (r, a) ↔ sideValue (jump b.exploration.lengths r) (toBool a) ≠ 0 := by
  have h := P184.jump_eq (branchPath b) a r
  change sideValue (jump b.exploration.lengths r) (toBool a) = _ at h
  rw [h]
  exact ⟨fun k => k.2.2, fun k => ⟨h0, hs, k⟩⟩

theorem survives_of {t : ℝ≥0} (h : (t : ℝ) < quantumClock 2 d g S) : Survives (pinchRun 2 d g) t :=
  (ENNReal.coe_lt_ofReal.2 h).trans_le (le_iSup (fun r => ENNReal.ofReal (quantumClock 2 d g r)) S)

/-- **The payload of a selected jump is the same for the two branches.** -/
theorem payload_eq (H : CommonPrefix d d' g g' S) (hd : P112.Marks d) (hg : P100.Fair g) (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r)) (hmono : Monotone (quantumClock 2 d g))
    (h0 : ∀ r, 0 ≤ quantumClock 2 d g r) (hM : MatchedJumps (cutReadout 2 (d, g))) (hR : CornerRegular (branchPath (cutReadout 2 (d, g))))
    (hM' : MatchedJumps (cutReadout 2 (d', g'))) {T : ℝ≥0} (hT : (T : ℝ) < quantumClock 2 d g S) {q : Split}
    (hl : ∀ t ≤ T, (pinchRun 2 d' g').lengths.val t = (pinchRun 2 d g).lengths.val t + q) {r : ℝ≥0} (hr0 : 0 < r) (hr : r ≤ T) {i : Bool}
    (hj : sideValue (jump (pinchRun 2 d g).lengths r) i ≠ 0) (G : S05.D → ℝ≥0∞) :
    jumpPayload (pinchRun 2 d' g') (r, i) G = jumpPayload (pinchRun 2 d g) (r, i) G := by
  obtain ⟨a, rfl⟩ : ∃ a : S07.Side, toBool a = i := by cases i; exacts [⟨.left, rfl⟩, ⟨.right, rfl⟩]
  have hrS : (r : ℝ) < quantumClock 2 d g S := (NNReal.coe_le_coe.2 hr).trans_lt hT
  have s1 : Survives (cutReadout 2 (d, g)).exploration r := survives_of hrS
  have s2 : Survives (cutReadout 2 (d', g')).exploration r := by
    have : (r : ℝ) < quantumClock 2 d' g' (H.time S) := by rw [← hclock S le_rfl]; exact hrS
    exact survives_of this
  have ej : jump (pinchRun 2 d' g').lengths r = jump (pinchRun 2 d g).lengths r := jump_shift hl hr0 hr
  have J1 : IsJump (branchPath (cutReadout 2 (d, g))) (r, a) := (jump_iff hr0 s1 a).2 hj
  have J2 : IsJump (branchPath (cutReadout 2 (d', g'))) (r, a) := (jump_iff hr0 s2 a).2 (by
    show sideValue (jump (pinchRun 2 d' g').lengths r) _ ≠ 0
    rw [ej]; exact hj)
  obtain ⟨m, ⟨c, hc, hct, hcs⟩, -⟩ := hM.2 (r, a) J1
  have hc0 : (rawCut 2 d g m).map (pinchChild 2 d g) = some c := hc
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc0
  have hxS : x.time ≤ S := by
    by_contra hn
    have k1 : (quantumClock 2 d g x.time).toNNReal = r := hct
    have k2 : quantumClock 2 d g x.time = r := by rw [← k1, Real.coe_toNNReal _ (h0 _)]
    have k3 := hmono (not_le.1 hn).le
    rw [k2] at k3
    exact absurd hrS (not_lt.2 k3)
  obtain ⟨x', hx', e1, e2⟩ := child_eq H hd hg hf hclock hx hxS
  have hc' : (cutReadout 2 (d', g')).exploration.offspring m = some (pinchChild 2 d' g' x') := by
    show (rawCut 2 d' g' m).map (pinchChild 2 d' g') = _
    rw [hx']; rfl
  have hct' : (pinchChild 2 d' g' x').time = r := e2.trans hct
  have hcs' : (pinchChild 2 d' g' x').side = toBool a := by
    obtain ⟨a', h1, h2, -⟩ := hM'.1 m _ hc'
    rw [hct'] at h2
    have h3 := (jump_iff hr0 s2 a').1 h2
    change sideValue (jump (pinchRun 2 d' g').lengths r) _ ≠ 0 at h3
    rw [ej] at h3
    have h4 := ((jump_iff (b := cutReadout 2 (d, g)) hr0 s1 a').2 h3).2.2
    have h5 := J1.2.2
    have h6 := hR.2.2.2.2.2.2 r
    rw [← h1]
    cases a <;> cases a'
    · rfl
    · exact (h6.elim (fun k => h5 k) fun k => h4 k).elim
    · exact (h6.elim (fun k => h4 k) fun k => h5 k).elim
    · rfl
  have k1 : cutAt (pinchRun 2 d g) r (toBool a) = some _ := cut_of hM J1 hc hct hcs
  have k2 : cutAt (pinchRun 2 d' g') r (toBool a) = some _ := cut_of hM' J2 hc' hct' hcs'
  unfold jumpPayload
  simp only [k1, k2, e1]

theorem kernel_eq {e e' : E} {T : ℝ≥0} {q : Split} (hl : ∀ t ≤ T, e'.lengths.val t = e.lengths.val t + q) {p : ℝ≥0 × Bool} (h0 : 0 < p.1)
    (hr : p.1 ≤ T) (G : S05.D → ℝ≥0∞) : jumpKernel 2 e' p G = jumpKernel 2 e p G := by
  unfold jumpKernel; rw [jump_shift hl h0 hr]

end CriticalFK.P757
