import CriticalFK.P1684Side
import CriticalFK.P1648Tops

/-! P1684: one slot followed through one caller, and from a caller to a disk cut off by a designated bridge. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l l' : ℕ}

theorem trace_pos (N : Nice c x P m) (hn : Named (reqs c) n) : ∃ d, mosaicCaller x n = some d ∧ 0 < (mosaicTrace x n).length := by
  obtain ⟨d, hd⟩ := N.sit.caller hn
  obtain ⟨l, e, t, -, he, -⟩ := N.sit.flag n hn .zero trivial
  exact ⟨d, hd, List.length_pos_of_mem (List.mem_of_getElem? he)⟩

/-- Two measured steps of one caller. -/
theorem side_between (N : Nice c x P m) (H : Here c x P m n l) (H' : Here c x P m n l') (s : F14.Side) :
    Near c x P m (dep c + 2) (sd x n s l') (sd x n s l) :=
  ((side_walk N H' s).mono (Nat.le_succ _)).trans (side_walk N H s).symm

/-- The same place of a side at two states. -/
theorem side_place {z w : PeelState (ST1.representative x.2.1.1.1)} {s : F14.Side} {h v : ℕ} {U : Crd} (vz : z.Valid)
    (hU : Slot z v U) (h1 : (z.frame.sideList s)[h]? = some v) (h2 : (w.frame.sideList s)[h]? = some v)
    (h3 : (z.frame.sideList s).take h = (w.frame.sideList s).take h) :
    ∃ U', Slot w v U' ∧ ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ (U' - U).1 = ε * (full (w.frame.sideList s) - full (z.frame.sideList s)).1 ∧
      ∀ ω : Weight, ω z.frame.active = 0 → ω w.frame.active = 0 → (U' - U).2 ω = ε * (full (w.frame.sideList s) - full (z.frame.sideList s)).2 ω := by
  cases s with
  | left =>
    obtain rfl := hU.unique vz (slot_left h1)
    refine ⟨_, slot_left h2, 1, .inl rfl, ?_, fun ω a1 a2 => ?_⟩
    · simp [full, S08.SlotFrame.sideList]
    · have h3 : z.frame.left.take h = w.frame.left.take h := h3
      simp [full, S08.SlotFrame.sideList, a1, a2, h3]
  | right =>
    obtain rfl := hU.unique vz (slot_right h1)
    refine ⟨_, slot_right h2, -1, .inr rfl, ?_, fun ω a1 a2 => ?_⟩
    · simp [full, S08.SlotFrame.sideList]
    · have h3 : z.frame.right.take h = w.frame.right.take h := h3
      simp [full, S08.SlotFrame.sideList, crn, h3]

theorem near_sign {k : ℕ} {U V A B : Crd} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : Near c x P m k A B) (h1 : (U - V).1 = ε * (A - B).1)
    (h2 : ∀ w ∈ P1630.even c x P m, (U - V).2 w = ε * (A - B).2 w) : Near c x P m (k + 1) U V := by
  rcases hε with rfl | rfl
  · exact (Fair.mono h (Nat.le_succ k)).congr (by simpa using h1) fun w hw => by simpa using h2 w hw
  · exact (Fair.neg h).congr (by simpa using h1) fun w hw => by simpa using h2 w hw

/-- **A slot at two measured steps of one caller.** -/
theorem slot_along (N : Nice c x P m) (H : Here c x P m n l) (H' : Here c x P m n l') (hl : l ≤ l') {z w v U}
    (hz : mosaicState x n l = some z) (hw : mosaicState x n l' = some w) (hU : Slot z v U) (hv : v ∈ w.disk.boundary) :
    ∃ U', Slot w v U' ∧ Near c x P m (dep c + 3) U' U := by
  obtain ⟨d, hd, h0⟩ := trace_pos N (here_named H)
  obtain ⟨z', hz', vz, az⟩ := here_state N H
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  obtain ⟨w', hw', vw, aw⟩ := here_state N H'
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  rcases hl.lt_or_eq with hlt | rfl
  swap
  · obtain rfl := Option.some.inj (hz.symm.trans hw)
    exact ⟨U, hU, Near.refl _⟩
  have D := side_between N H H'
  simp only [sd_eq hz, sd_eq hw] at D
  rcases (P1647.mem_boundary vz).1 (hU.mem vz) with rfl | rfl | ⟨s, h, h1⟩
  · exact (P1647.active_gone hd hlt hz hw hv).elim
  · -- the target
    obtain ⟨z0, hz0, -⟩ := P1648.zero_state hd
    have ht : w.frame.target = z.frame.target := (P1647.target_state hd hz0 hw).trans (P1647.target_state hd hz0 hz).symm
    obtain rfl := hU.unique vz (slot_target z)
    refine ⟨_, ht ▸ slot_target w, ((D .left).mono (Nat.le_succ _)).congr ?_ fun ω hω => ?_⟩
    · simp [full, S08.SlotFrame.sideList]
    · simp [full, S08.SlotFrame.sideList, (az ω hω).1, (aw ω hω).1]
  -- entries below the least length stay
  have stay : ∀ i < P965.low x n l l' s, (z.frame.sideList s)[i]? = (w.frame.sideList s)[i]? := fun i hi => by
    have h2 := (P1647.low_le hl le_rfl s).trans_eq (P1647.sideLen_eq hw s)
    have h3 := List.getElem?_eq_getElem (show i < (w.frame.sideList s).length by omega)
    rw [h3, (P1647.side_old hd h0 hl hz hw h3).2 hi]
  have pre : ∀ k ≤ P965.low x n l l' s, (z.frame.sideList s).take k = (w.frame.sideList s).take k := fun k hk => by
    refine List.ext_getElem? fun i => ?_
    rw [List.getElem?_take, List.getElem?_take]
    split_ifs with hi
    · exact stay i (by omega)
    · rfl
  rcases (P1647.mem_boundary vw).1 hv with rfl | rfl | ⟨s', h', h2⟩
  · -- the slot has become the active one
    obtain ⟨s', h2⟩ := P1647.top_old hd h0 hlt hz hw (hU.mem vz)
    obtain ⟨rfl, rfl⟩ := P1647.side_unique vz.2.1 h1 h2
    have hlow : (w.frame.sideList s).length ≤ P965.low x n l l' s := by
      obtain ⟨i, i1, i2, i3⟩ : P965.low x n l l' s ∈ {k | ∃ i, l ≤ i ∧ i ≤ l' ∧ k = P965.sideLen x n i s} :=
        Nat.sInf_mem ⟨_, l, le_rfl, hl, rfl⟩
      rw [i3, ← P1647.sideLen_eq hw]
      rcases i2.lt_or_eq with h | rfl
      · exact (P1648.old_below hd hlt hz hw h2 i1 h).le
      · exact le_rfl
    have h3 := pre _ hlow
    rw [List.take_length] at h3
    refine ⟨0, slot_active w, ?_⟩
    cases s with
    | left =>
      obtain rfl := hU.unique vz (slot_left h1)
      have h3 : z.frame.left.take w.frame.left.length = w.frame.left := h3
      refine near_sign (.inl rfl) (D .left) ?_ fun ω hω => ?_
      · simp [full, S08.SlotFrame.sideList]
      · simp [full, S08.SlotFrame.sideList, (az ω hω).1, (aw ω hω).1, h3]
    | right =>
      obtain rfl := hU.unique vz (slot_right h1)
      have h3 : z.frame.right.take w.frame.right.length = w.frame.right := h3
      refine near_sign (.inr rfl) (D .right) ?_ fun ω hω => ?_
      · simp [full, S08.SlotFrame.sideList, crn]
      · simp [full, S08.SlotFrame.sideList, crn, h3]
  · obtain ⟨z0, hz0, -⟩ := P1648.zero_state hd
    exact (P1647.target_side vz.2.1 h1 ((P1647.target_state hd hz0 hw).trans (P1647.target_state hd hz0 hz).symm)).elim
  · obtain ⟨k1, k2⟩ := P1647.side_old hd h0 hl hz hw h2
    have k3 := k1.1 (hU.mem vz)
    obtain ⟨rfl, rfl⟩ := P1647.side_unique vz.2.1 h1 (k2 k3)
    obtain ⟨U', hU', ε, hε, e1, e2⟩ := side_place vz hU h1 h2 (pre _ k3.le)
    exact ⟨U', hU', near_sign hε (D s) e1 fun ω hω => e2 ω (az ω hω).1 (aw ω hω).1⟩

/-- **From a state to the rim of the disk cut off by a bridge.** -/
theorem slot_child {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)} (hpe : IsPeelEvent x.2.1 z e) {s j}
    (hs : e.step = .bridge s j) {k v r : ℕ} {U : Crd} (hj : Fair c x P m k (full e.child.boundary))
    (ha : ∀ w ∈ P1630.even c x P m, w z.frame.active = 0) (hU : Slot z v U) (hr : e.child.boundary[r]? = some v) :
    Near c x P m (k + 1) (crn e.child.boundary r) U := by
  have hj' : j + 2 ≤ (z.frame.sideList s).length := by
    have h := hpe.2.2.2.1
    rw [hs] at h
    simp only [S08.lengthStep] at h
    split_ifs at h with h1
    cases s <;> exact h1
  rw [P799.bridgeBoundaries_of _ _ z e hpe s j hs] at hr hj ⊢
  cases s with
  | left =>
    simp only [P799.bridgeList, S08.SlotFrame.sideList] at hr hj hj' ⊢
    have hl := (List.getElem?_eq_some_iff.1 hr).1
    rw [List.length_reverse, List.length_drop] at hl
    have h1 : z.frame.left[z.frame.left.length - 1 - r]? = some v := by
      rw [List.getElem?_reverse (by simpa using hl), List.getElem?_drop, List.length_drop] at hr
      rw [← hr]; congr 1; omega
    obtain rfl := hU.unique hpe.1 (slot_left h1)
    have h2 : z.frame.left = z.frame.left.take (z.frame.left.length - j) ++ z.frame.left.drop (z.frame.left.length - j) := (List.take_append_drop _ _).symm
    refine ((fair_two (n := 0)).add fair_one).mono (Nat.succ_le_succ (Nat.zero_le k)) |>.congr ?_ fun w hw => ?_
    · simp [crn]; omega
    · have h3 : z.frame.left.length - 1 - r + 1 = z.frame.left.length - j + (j - r) := by omega
      have h4 : total (z.frame.left.take (z.frame.left.length - 1 - r)) w + w v =
          total (z.frame.left.take (z.frame.left.length - j)) w + total ((z.frame.left.drop (z.frame.left.length - j)).take (j - r)) w := by
        rw [← take_succ_total h1, h3, List.take_add, total_append]
      have h5 : total z.frame.left w = total (z.frame.left.take (z.frame.left.length - j)) w + total (z.frame.left.drop (z.frame.left.length - j)) w := by
        rw [← total_append, ← h2]
      have h6 := take_reverse_total (L := z.frame.left.drop (z.frame.left.length - j)) (q := r) (by rw [List.length_drop]; omega) w
      rw [List.length_drop, show z.frame.left.length - (z.frame.left.length - j) - r = j - r by omega] at h6
      simp only [Prod.snd_sub, Pi.sub_apply, crn_snd, Prod.snd_add, Pi.add_apply, h6, ha w hw]
      linarith
  | right =>
    simp only [P799.bridgeList, S08.SlotFrame.sideList] at hr hj hj' ⊢
    have hl := (List.getElem?_eq_some_iff.1 hr).1
    rw [List.length_drop] at hl
    have h1 : z.frame.right[z.frame.right.length - j + r]? = some v := by rw [← hr, List.getElem?_drop]
    obtain rfl := hU.unique hpe.1 (slot_right h1)
    have h2 : z.frame.right = z.frame.right.take (z.frame.right.length - j) ++ z.frame.right.drop (z.frame.right.length - j) := (List.take_append_drop _ _).symm
    refine (hj.mono (Nat.le_succ k)).congr ?_ fun w hw => ?_
    · simp [crn, full]; omega
    · have h5 : total z.frame.right w = total (z.frame.right.take (z.frame.right.length - j)) w + total (z.frame.right.drop (z.frame.right.length - j)) w := by
        rw [← total_append, ← h2]
      have h4 : total (z.frame.right.take (z.frame.right.length - j + r)) w =
          total (z.frame.right.take (z.frame.right.length - j)) w + total ((z.frame.right.drop (z.frame.right.length - j)).take r) w := by
        rw [List.take_add, total_append]
      simp only [Prod.snd_sub, Pi.sub_apply, crn_snd, full, h4, h5]
      ring

end CriticalFK.P1684
