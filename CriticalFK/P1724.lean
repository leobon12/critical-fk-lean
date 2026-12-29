import CriticalFK.P1724Tree
import CriticalFK.P650Plan
import CriticalFK.P474Nondegenerate
import CriticalFK.P201Loops
import CriticalFK.P460LoopsMain
import CriticalFK.P460Trunk

/-! P1724: **`P650.Gap8`**, the loops of the disk are the boundaries of the positive pieces and the images of the loops of the pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1724
open S44 (cutConst levelLaw)
open S43 (nodeState ActiveNode)
open P475 (wimg Kd wimg_pts)
open P650 (Smp pc cht fld nst br law Fits Nests Loops)

variable {w : Smp} {n : ℕ} {c : S05.PinchDisk S05.D}

/-- A piece is a child of the branch. -/
theorem piece_child (h : pc w n = some c) : ∃ m, (br w).exploration.offspring m = some c := by
  unfold pc at h
  split at h
  · exact absurd h (by simp)
  · unfold S07.jumpComponent at h
    split_ifs at h with h1
    exact ⟨_, h⟩

/-- A child of the branch is a piece. -/
theorem child_piece (hM : S07.MatchedJumps (br w)) {m : ℕ} (h : (br w).exploration.offspring m = some c) : ∃ n, pc w n = some c := by
  obtain ⟨a, ha, hj, -⟩ := hM.1 m c h
  obtain ⟨n, hn⟩ := ((P142.isJumpEnumeration.2 (P650.path w)).1 _).1 hj
  refine ⟨n, ?_⟩
  have H : ∃ n d, (br w).exploration.offspring n = some d ∧ d.time = c.time ∧ d.side = S07.toBool a := ⟨m, c, h, rfl, ha.symm⟩
  have e : pc w n = S07.jumpComponent (br w) c.time a := by unfold pc; rw [hn]
  rw [e]; unfold S07.jumpComponent
  rw [dite_eq_left H, (hM.2 _ hj).unique (Nat.find_spec H) ⟨c, h, rfl, ha.symm⟩]
  exact h

/-- The automorphism in `cht` does not change the image of the disk. -/
theorem cht_image (h : pc w n = some c) : cht w n '' points dWin = c.chart '' points dWin := by
  have e : cht w n = c.chart ∘ P157.mv (P650.unit c, P650.dsk w n) := by unfold cht; rw [h]
  rw [e, image_comp, (P157.mv_onto _).2.image_eq]

theorem cht_wimg (h : pc w n = some c) : wimg (cht w n) = wimg c.chart := by unfold wimg; rw [cht_image h]

/-- **The loops of the disk and of the pieces**, on one sample. -/
theorem loops_of (K : Kd 0 (br w) w.1.2.2) (hM : S07.MatchedJumps (br w)) (hR : S43.IsNestedReadout dWin 0 w.1.2.2 (nst w.1.2.2))
    (hN : Nests w) : Loops w := by
  obtain ⟨e, he⟩ := hR
  -- a vertex and its loop
  have tr : ∀ s, (ST3.occurrenceLoop (e s)).trace = OnePoint.some '' frontier (points (nodeState dWin 0 w.1.2.2 s.1).1) := fun s =>
    trace_of (node_bdd _ _ _) (he s).2
  have ins : ∀ s, ST3.loopInterior (ST3.occurrenceLoop (e s)) = OnePoint.some '' points (nodeState dWin 0 w.1.2.2 s.1).1 := fun s =>
    P618.loopInterior_eq (he s).1 (node_bdd _ _ _) (node_conn s.2.1 s.2.2) (he s).2
  -- the boundary of a piece
  have bd : ∀ m c, (br w).exploration.offspring m = some c → c.image '' Icc 0 c.perimeter = frontier (points (wimg c.chart)) := fun m c hc => by
    rw [K.img m c hc, wimg_pts (K.conf m c hc)]
  refine ⟨fun i => ?_, fun n c hc hp => ?_, fun n c hc j => ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective i
    obtain ⟨m, c, hc, h⟩ := down K s.2.1 s.2.2
    obtain ⟨n, hn⟩ := child_piece hM hc
    rcases h with ⟨hp, h⟩ | ⟨t, ht, ha, h⟩
    · exact Or.inl ⟨n, c, hn, hp, by rw [tr s, h, bd m c hc]⟩
    · right
      have hN' := hN n c hn
      rw [cht_wimg hn] at hN'
      obtain ⟨f, hf⟩ := hN'
      refine ⟨n, c, hn, f ⟨t, ht, ha⟩, ?_⟩
      rw [tr s, h, (hf ⟨t, ht, ha⟩).2, image_image]
  · obtain ⟨m, hm⟩ := piece_child hc
    obtain ⟨k, hk, h1, -⟩ := pos_vertex K hm hp
    refine ⟨e ⟨[k], by simp, hk⟩, ?_, ?_⟩
    · rw [tr]; show OnePoint.some '' frontier (points (nodeState dWin 0 w.1.2.2 [k]).1) = _
      rw [h1, bd m c hm]
    · rw [ins]; show OnePoint.some '' points (nodeState dWin 0 w.1.2.2 [k]).1 = _
      rw [h1, wimg_pts (K.conf m c hm), ← cht_image hc, image_image, P189.points_disk]
  · obtain ⟨m, hm⟩ := piece_child hc
    have hN' := hN n c hc
    rw [cht_wimg hc] at hN'
    obtain ⟨f, hf⟩ := hN'
    obtain ⟨⟨t, ht, ha⟩, rfl⟩ := f.surjective j
    obtain ⟨s, hs, hs', h⟩ := up K hm ht ha
    obtain ⟨h1, h2⟩ := hf ⟨t, ht, ha⟩
    refine ⟨e ⟨s, hs, hs'⟩, ?_, ?_⟩
    · rw [tr]; show OnePoint.some '' frontier (points (nodeState dWin 0 w.1.2.2 s).1) = _
      rw [h, h2, image_image]
    · rw [ins]; show OnePoint.some '' points (nodeState dWin 0 w.1.2.2 s).1 = _
      rw [h, h1, image_image]

/-- **The loops of the disk**, from named statements of S44. -/
theorem Gap8_of (h1 : CriticalFK.S44.P5_3) (h2 : CriticalFK.S44.P5_3_mixed) (h3 : CriticalFK.S44.TourUnique) (h4 : CriticalFK.S44.Q13_fresh)
    (h5 : CriticalFK.S44.Q17_return) (h6 : CriticalFK.S44.Q13_grid) : CriticalFK.P650.Gap8 := by
  intro _ _ hN
  have I : P475.Inp := ⟨P201.U6_1a_new, P460.Q13_trunk_of, P474.critMap_exists_of h1, h3, P463.Q13_transport_of,
    P460.Q13_loops_of P201.U6_1a_new, h4, h1, h5⟩
  filter_upwards [hN, P650.ae_always (P475.always_kd I h6), P650.fld_ae P650.nst_spec.2.2,
    P650.ae_mix (q := fun p => S07.MatchedJumps (S07.cutReadout 2 p)) fun ρ hρ => (h2 ρ hρ).mono fun p hp => hp.2.2.2.2.1] with w a b c d
  exact loops_of b.2 d c.1 a

end CriticalFK.P1724
