import CriticalFK.P1684Back
import CriticalFK.P1684Cons
import CriticalFK.P1684Meet
import CriticalFK.P1648Read

/-! P1684: what a slice of a designated ring reads, with fair cuts; the rim of a measured state is fair. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683 P965
open P865 hiding reqs
open P1345 (Tiled loAt hiAt loAt_eq hiAt_eq outerAt_cut)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}

theorem full_state {z : PeelState (ST1.representative x.2.1.1.1)} (vz : z.Valid) :
    (full z.disk.boundary).1 = (full z.frame.left).1 + (full z.frame.right).1 + 2 ∧
      ∀ w : Weight, w z.frame.active = 0 → w z.frame.target = 0 → (full z.disk.boundary).2 w = (full z.frame.left).2 w + (full z.frame.right).2 w := by
  constructor
  · have := (slots_perm vz).length_eq
    simp only [S08.SlotFrame.slots, List.length_append, List.length_cons, List.length_nil, List.length_reverse] at this
    change (z.disk.boundary.length : ℤ) = z.frame.left.length + z.frame.right.length + 2
    omega
  · intro w h1 h2
    change total z.disk.boundary w = total z.frame.left w + total z.frame.right w
    rw [total_perm (slots_perm vz)]
    simp only [S08.SlotFrame.slots, total_append, total_cons, total_nil, total_reverse, h1, h2]
    ring

/-- **A measured state has a fair rim.** -/
theorem state_fair (N : Nice c x P m) (H : Here c x P m n T) (hb : Busy c n) {w} (hw : mosaicState x n T = some w) :
    Fair c x P m (dep c + 2) (full w.disk.boundary) := by
  obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
  obtain ⟨z, hz, vz, az⟩ := here_state N (here_zero N H)
  obtain ⟨w', hw', vw, aw⟩ := here_state N H
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  have e0 : z.disk = d.disk := by
    obtain rfl := Option.some.inj (hz.symm.trans (P874.requestState_zero hd)); rfl
  have R := rim_fair N hb hd
  rw [← e0] at R
  have G : Fair c x P m (dep c + 1) ((sd x n .left T - sd x n .left 0) + (sd x n .right T - sd x n .right 0)) := Fair.add (side_walk N H .left) (side_walk N H .right)
  have hq : (reqs c).length + 2 ≤ dep c + 1 := by unfold dep; omega
  refine ((R.mono hq).add G).congr ?_ fun ω hω => ?_
  · rw [sd_eq hw, sd_eq hw, sd_eq hz, sd_eq hz]
    change _ = (full z.disk.boundary).1 + (((full w.frame.left).1 - (full z.frame.left).1) + ((full w.frame.right).1 - (full z.frame.right).1))
    rw [(full_state vz).1, (full_state vw).1]; ring
  · rw [sd_eq hw, sd_eq hw, sd_eq hz, sd_eq hz]
    change _ = (full z.disk.boundary).2 ω + (((full w.frame.left).2 ω - (full z.frame.left).2 ω) + ((full w.frame.right).2 ω - (full z.frame.right).2 ω))
    rw [(full_state vz).2 ω (az ω hω).1 (az ω hω).2, (full_state vw).2 ω (aw ω hω).1 (aw ω hω).2]; ring

/-- What a slice of a designated ring reads. -/
structure Read (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (i : ℕ) (r : MosaicRequest)
    (z : PeelState (ST1.representative x.2.1.1.1)) (e : PeelEvent (ST1.representative x.2.1.1.1)) (s : F14.Side) (runs : List ℕ) (ρ lo hi : ℕ) : Prop where
  state : mosaicState x r.address (firstAt x P m (reqs c) i) = some z
  event : (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e
  step : e.step = .face s runs
  peel : IsPeelEvent x.2.1 z e
  exact : Exact z.disk
  succ : mosaicState x r.address (firstAt x P m (reqs c) i + 1) = some e.after
  pos : 0 < runs.length
  face : EmbeddedFace x.2.1 z s runs e.child e.after.disk
  off : ρ ∉ e.after.disk.boundary
  zero : ∀ w ∈ P1630.even c x P m, w ρ = 0
  ring : P1646.Ring (facePanel x.2.1 z e) (!decide (s = .left)) runs.length runs.sum
      (fun r => if r = 0 then ρ else e.after.disk.boundary[r - 1]?.getD 0) (fun r => e.child.boundary[(runs.sum - r) % runs.sum]?.getD 0)
  lt : lo < hi
  le : hi ≤ runs.length
  labels : ∀ b, sliceLabels (readMosaicPiece x P (reqs c) m i r) b = ((facePanel x.2.1 z e).interface lo hi b).map Prod.fst
  outLo : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) lo)
  outHi : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) hi)
  inLo : Fair c x P m (cutd c) (inns (facePanel x.2.1 z e) lo)
  inHi : Fair c x P m (cutd c) (inns (facePanel x.2.1 z e) hi)
  outAll : Fair c x P m (cutd c) (outs (facePanel x.2.1 z e) runs.length)

theorem face_cuts (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : isRing r = true) :
    ∃ z e s runs ρ lo hi, Read c x P m i r z e s runs ρ lo hi := by
  have hi0 : i ∈ rings (reqs c) r.address := mem_rings.2 ⟨r, hi, hr, rfl⟩
  obtain ⟨d, z, e, s, runs, hd, hz, he, hs, HT, -, hin⟩ := P1345.ring_tiled N.adm hi hr
  obtain ⟨z', hz', hpe, hx, -, hz1⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  have hF := P1172.event_face hpe hs
  have hpos := hF.1
  obtain ⟨ρ, hρ, H⟩ := P1646.face_ring hpe.1.1 hs hF (P874.valid_pos hpe.1)
  have hm0 : i ∈ P1345.mates x P m (reqs c) r.address i := Finset.mem_filter.2 ⟨hi0, rfl⟩
  have hsl : ∀ j ∈ P1345.mates x P m (reqs c) r.address i, ∀ b w, slots x P m (reqs c) j b w = ∑ o ∈ span x P m (reqs c) j, cell (facePanel x.2.1 z e) b w o := by
    intro j hj b w
    obtain ⟨hj, hf⟩ := Finset.mem_filter.1 hj
    obtain ⟨r', hr', h1, ha⟩ := mem_rings.1 hj
    have hz2 : mosaicState x r'.address (firstAt x P m (reqs c) j) = some z := by rw [ha, hf]; exact hz
    have he2 : (mosaicTrace x r'.address)[firstAt x P m (reqs c) j]? = some e := by rw [ha, hf]; exact he
    exact slots_span hr' (slots_ring hr' h1 (N.adm.valid j r' hr') hz2 he2 b).2.2
  have hch : ∀ j ∈ P1345.mates x P m (reqs c) r.address i, ∃ q, (reqs c)[j]? = some q ∧ q.isChunk = true := fun j hj => slice_chunk (Finset.mem_filter.1 hj).1
  obtain ⟨⟨G1, G2⟩, G3, G4⟩ := cut_fair HT hch hsl hin hm0
  obtain ⟨g1, g2, -⟩ := slots_ring hi hr (N.adm.valid i r hi) hz he true
  refine ⟨z, e, s, runs, ρ, _, _, ⟨hz, he, hs, hpe, hx, hz1, hpos, hF, hρ, fun w hw => ?_, H, HT.pos i hm0, HT.top i hm0, fun b => ?_, G1, G2, G3, G4, ?_⟩⟩
  · obtain ⟨R, S, hR, -, -, -, hb, hl, -⟩ := H.ex
    obtain ⟨j, hj, hj0⟩ := hR.surj 0 hpos
    have hlab := hl j hj
    rw [hj0] at hlab
    obtain ⟨i', r', hi', h1, h2, h3, h4, h5⟩ := ring_full N.adm hi0 he hs (hb j hpos)
    obtain ⟨g1, g2, g3⟩ := slots_ring (z := z) (e := e) hi' h1 (N.adm.valid i' r' hi') (by rw [h2, h3]; exact hz) (by rw [h2, h3]; exact he) true
    have hmem : ρ ∈ sliceLabels (readMosaicPiece x P (reqs c) m i' r') true := by
      rw [g3]
      unfold RingPanel.interface
      rw [List.zipIdx_map_fst]
      exact List.mem_filterMap.2 ⟨j, List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨h4, h5, hj⟩⟩, by simpa using hlab⟩
    refine even_glued hw hi' (ring_jump h1).1 g1 (g2 ▸ List.mem_singleton_self _) (List.mem_append_right _ hmem) hρ ?_
    rw [g3] at hmem
    exact outer_off hpe.1.1 hmem
  · rw [loAt_eq hi, hiAt_eq hi]; exact (slots_ring hi hr (N.adm.valid i r hi) hz he b).2.2
  · obtain ⟨g, -⟩ := good_slices (x := x) (P := P) (m := m) hch
    refine (fair_good (g.mono (Nat.le_succ _))).congr (ring_lengths N.adm hi0 he hs).1.symm fun w _ => ?_
    exact (ring_slots N.adm hi0 hz he hs true w).symm

end CriticalFK.P1684
