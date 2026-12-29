import CriticalFK.P1793Dep
import CriticalFK.P1804Side

/-! P1793, one sample: a slot which the caller `n` consumes, and which is on no rim at or above `n`, was made by an earlier operation of `n`
itself: a sweep, or the outer side of a slice (`source_same`, `inner_no`, `central_no`). `outer_dep`: its distance after such a slice. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P799 P872 P873 P1649 P1514
open P865 hiding reqs
open P866 (rim)
open P1804 (rim_eq dart_of_rim caller_of_rim prefix_of_under roots_disjoint st sp st_eq sp_eq)
open P965 (sideLen)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n n' a : S12.Address} {l u h i j v b δ : ℕ} {r : MosaicRequest}

/-- Below a child which takes `v` off, `v` is an old slot. -/
theorem old_below (H : Alive x n) (hv : Bd x n j v) {s : ℕ} (hs : Under (child n s) a) {z} (hz : mosaicState x a l = some z)
    {d} (hd : d ∈ range z.disk.dart) (hdv : sideNumber d = v) : v ∈ z.disk.boundary := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x a = some c := by
    cases h : mosaicCaller x a with
    | none => simp [mosaicState, h] at hz
    | some c => exact ⟨c, rfl⟩
  obtain ⟨d', hd', hsub⟩ := under_some hs hc
  have hL : Lies x (child n s) v := ⟨d, hsub (st_sub hc l ⟨z, hz, hd⟩), hdv⟩
  obtain ⟨e, he, h3, -⟩ := child_rel H ⟨d', hd'⟩
  have hl : j ≤ birthStep x n s := not_lt.1 fun h => (h3 v hL).2 j h hv
  obtain ⟨-, p, h5⟩ := (h3 v hL).1 j hl hv
  have hm := P1804.rim_mem h5
  rw [rim_eq hd'] at hm
  have h0 : OldBoundary d'.disk.boundary d'.disk := by
    obtain ⟨w, hw, he⟩ := P1648.zero_state hd'
    have := P866.old_at_self (P1118.state_fit hw).injective
    rwa [he] at this
  exact P1647.old_mem (P1648.old_run hc (P1648.old_down hd' h0 hs hc) hz) hm ⟨d, hd, hdv⟩

theorem rim_below (H : Alive x n) (hv : Bd x n j v) {s : ℕ} (hs : Under (child n s) a) {c} (hc : mosaicCaller x a = some c) (hL : Lies x a v) :
    v ∈ rim x (child n s) := by
  obtain ⟨d', hd', hsub⟩ := under_some hs hc
  have hL : Lies x (child n s) v := hL.imp fun _ h => ⟨hsub h.1, h.2⟩
  obtain ⟨e, he, h3, -⟩ := child_rel H ⟨d', hd'⟩
  have hl : j ≤ birthStep x n s := not_lt.1 fun h => (h3 v hL).2 j h hv
  obtain ⟨-, p, h5⟩ := (h3 v hL).1 j hl hv
  exact P1804.rim_mem h5

variable {q : MosaicRequests}

/-- **The maker is the consumer.** `v` is new at the state `l` of `n'` and later on a side of `n'`; it is on the boundary of a state of `n`. -/
theorem source_same (A : Adm x P q m) (hn : Occurs q n) (hn' : Occurs q n') (H : Alive x n) (H' : Alive x n') (hv : Bd x n j v)
    (hoff : ∀ a, a <+: n → v ∉ rim x a) {z} (hz : mosaicState x n' l = some z) (hnew : v ∉ z.disk.boundary) (hu : Bd x n' u v) (hlu : l ≤ u) :
    n' = n := by
  obtain ⟨c, hc⟩ := H.1
  obtain ⟨c', hc'⟩ := H'.1
  obtain ⟨w, hw, hwv⟩ := hu
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hwv
  obtain ⟨w1, hw1, hwv1⟩ := id hv
  obtain ⟨d1, h3, h4⟩ := P1647.slot_of hwv1
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  rcases nest A.unique hn hn' hc hc' with h | h | h
  · rcases under_strict h with h | ⟨s, h⟩
    · exact h.symm
    · exact (hnew (old_below H hv h hz ((state_anti hc' hlu hz hw).2 h1) h2)).elim
  · rcases under_strict h with h | ⟨s, h⟩
    · exact h
    · exact (hoff _ (prefix_of_under h) (rim_below H' ⟨w, hw, hwv⟩ h hc ⟨d, st_sub hc _ ⟨w1, hw1, h3⟩, h2⟩)).elim
  · exact (Set.disjoint_left.1 h (st_sub hc _ ⟨w1, hw1, h3⟩) (st_sub hc' _ ⟨w, hw, h1⟩)).elim

/-- A slot on the inner side of a ring does not come to a caller off whose rims it is. -/
theorem inner_no (A : Adm x P q m) (hn : Occurs q n) (hn' : Occurs q n') (H : Alive x n) (hv : Bd x n j v)
    (hoff : ∀ a, a <+: n → v ∉ rim x a) {z e} (hz : mosaicState x n' l = some z) (he : (mosaicTrace x n')[l]? = some e) (hnew : v ∉ z.disk.boundary)
    (hv' : v ∈ e.child.boundary) : False := by
  have H' := alive_step he
  obtain ⟨c, hc⟩ := H.1
  obtain ⟨c', hc'⟩ := H'.1
  obtain ⟨d, h1, h2⟩ := P1647.slot_of hv'
  have hA := child_at hc' he h1
  have hd : d ∈ range z.disk.dart := by
    obtain ⟨z', e', k1, k2, k3, -⟩ := hA
    cases hz.symm.trans k1; exact k3
  obtain ⟨w1, hw1, hwv1⟩ := id hv
  obtain ⟨d1, h3, h4⟩ := P1647.slot_of hwv1
  obtain rfl := P656.sideNumber_injective (h2.trans h4.symm)
  rcases nest A.unique hn hn' hc hc' with h | h | h
  · rcases under_strict h with rfl | ⟨s, h⟩
    · rcases le_or_gt j l with h5 | h5
      · have := P866.old_later hc h5 hw1 hz
        exact hnew (P1647.old_mem this hwv1 ⟨d, hd, h2⟩)
      · exact Set.disjoint_left.1 (at_st hc h5) hA ⟨w1, hw1, h3⟩
    · exact hnew (old_below H hv h hz hd h2)
  · rcases under_strict h with rfl | ⟨s, h⟩
    · rcases le_or_gt j l with h5 | h5
      · have := P866.old_later hc h5 hw1 hz
        exact hnew (P1647.old_mem this hwv1 ⟨d, hd, h2⟩)
      · exact Set.disjoint_left.1 (at_st hc h5) hA ⟨w1, hw1, h3⟩
    · obtain ⟨d', hd', hsub⟩ := under_some h hc
      obtain ⟨e', c2, hc2, he', hdisk, h5, h6, -⟩ := birth_data hd'
      have hl : birthStep x n' s = l := by
        by_contra hne
        exact Set.disjoint_left.1 (at_disj hc2 hne) (h6 (h5 ▸ hsub (st_sub hc _ ⟨w1, hw1, h3⟩))) (child_at hc2 he h1)
      rw [hl, he] at he'
      cases he'
      exact hoff _ (prefix_of_under h) (by rw [rim_eq hd', hdisk]; exact hv')
  · exact Set.disjoint_left.1 h (st_sub hc _ ⟨w1, hw1, h3⟩) (st_sub hc' _ (at_sub _ hA))

/-- Neither does a slot of the central ring. -/
theorem central_no (H : Alive x n) (hv : Bd x n j v) (hoff : ∀ a, a <+: n → v ∉ rim x a) : v ∉ rim x [] ∧ v ∉ rim x [0] := by
  refine ⟨hoff [] List.nil_prefix, fun h => ?_⟩
  obtain ⟨c, hc⟩ := H.1
  obtain ⟨w1, hw1, hwv1⟩ := hv
  obtain ⟨d, h3, h4⟩ := P1647.slot_of hwv1
  have h1 := st_sub hc _ ⟨w1, hw1, h3⟩
  rcases under_root n with h' | h'
  · exact Set.disjoint_left.1 (roots_disjoint hc) ((under_some h' hc).choose_spec.2 h1) (dart_of_rim h h4)
  · exact hoff _ (prefix_of_under h') h

/-- **The distance after a slice.** -/
theorem outer_dep (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) (hv : (readMosaicPiece x P (mosaicRequests h) m i r).Valid P (mosaicRequests h) m)
    (hs : (v, δ) ∈ chartInterface x P h m (i, true, 0)) :
    Alive x r.address ∧ ∃ z e s runs, mosaicState x r.address (firstAt x P m (mosaicRequests h) i) = some z ∧
      (mosaicTrace x r.address)[firstAt x P m (mosaicRequests h) i]? = some e ∧
      mosaicState x r.address (firstAt x P m (mosaicRequests h) i + 1) = some e.after ∧ e.step = .face s runs ∧
      v ∉ z.disk.boundary ∧ Bd x r.address (firstAt x P m (mosaicRequests h) i + 1) v ∧ ¬ IsT x r.address (firstAt x P m (mosaicRequests h) i + 1) v ∧
      Dep x r.address (firstAt x P m (mosaicRequests h) i + 1) s
        (if s = .left then st x P m (mosaicRequests h) i + δ - 1 else sp x P m (mosaicRequests h) i - 1 - δ) v := by
  obtain ⟨H, z, e, s, runs, h1, h2, h3, h4, h5, h6, h7⟩ := P1804.outer_slot hi hr hv hs
  have hT : ¬ IsT x r.address (firstAt x P m (mosaicRequests h) i + 1) v := fun hT =>
    h5 (by
      obtain ⟨z', hz', hb⟩ := ((isT_iff H ⟨z, h1⟩ ⟨_, h3⟩).2 hT).bd H
      cases h1.symm.trans hz'; exact hb)
  refine ⟨H, z, e, s, runs, h1, h2, h3, h4, h5, ⟨_, h3, h6⟩, hT, ?_⟩
  have hwv := H.valid h3
  rcases (P1649.mem_boundary hwv).1 h6 with rfl | rfl | ⟨σ, g, hg⟩
  · refine .inl ⟨?_, _, h3, rfl⟩
    obtain ⟨z0, e0, s0, runs0, k1, -, k3, k4, k5, ⟨ρ, k6, k7⟩, -⟩ := P1648.face_read hi hr hv
    have hf : firstAt x P m (mosaicRequests h) i = requestStep x P (mosaicRequests h) m r.address (.beforeJump i) := by
      simp [requestStep, (jump_step hi (ring_jump hr).1 hv).1]
    have hz := k1.1
    have he := k1.2
    rw [← hf] at hz he
    cases h1.symm.trans hz
    cases h2.symm.trans he
    cases h4.symm.trans k3
    obtain ⟨c, hc⟩ := H.1
    obtain ⟨z', hz', hpe, -, -, -⟩ := step_data hc he
    cases hz.symm.trans hz'
    obtain ⟨o1, o2⟩ := P1514.ring_outer hr hv (by rw [← firstAt_eq hi]; exact he) h4
    have hN : 2 ≤ runs.length := by
      by_contra hN
      have hm := hs
      rw [k7, List.mem_filter, List.mem_zipIdx_iff_getElem?] at hm
      obtain ⟨h8, h9⟩ := hm
      have h9 : e.after.frame.active ∈ e.after.disk.boundary := by simpa using h9
      dsimp only at h8
      rw [List.getElem?_map] at h8
      obtain ⟨w, hw, h8⟩ := Option.map_eq_some_iff.1 h8
      have hw0 : w = 0 := by
        have := List.mem_of_getElem? hw
        split_ifs at this <;> rw [List.mem_range'_1] at this <;> omega
      rw [ite_eq_left hw0] at h8
      exact k6 (h8 ▸ h9)
    obtain ⟨-, -, g3, -, g5, -⟩ := P1648.outer_one hi hr hv hc H.2 k1 h4 hN hwv hpe
    obtain ⟨-, -, g6⟩ := (g5 (P1648.act0 s runs.length) δ).1 ⟨_, _, _, rfl, rfl, g3, hs⟩
    rw [st_eq hi, sp_eq hi, o1, o2]
    clear g3 g5 k7
    generalize ⌊(runs.length : ℝ) * (cuts m r).1⌋₊ = lo at *
    generalize ⌊(runs.length : ℝ) * (cuts m r).2⌋₊ = hi' at *
    cases s <;> simp only [P1648.low0, P1648.act0, reduceCtorEq, ite_true, ite_false] at g6 ⊢ <;> omega
  · exact (hT ⟨_, h3, rfl⟩).elim
  · obtain ⟨rfl, h8⟩ := h7 σ g ⟨_, h3, hg⟩
    refine .inr (.inr ⟨g, ?_, _, h3, hg⟩)
    split_ifs at h8 ⊢ <;> omega

end CriticalFK.P1793
