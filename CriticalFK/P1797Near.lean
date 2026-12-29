import CriticalFK.P1684Many
import CriticalFK.P1629Walk

/-! P1797: fair pairs which count ALL slots, and one slot followed through one caller. The proofs are those of P1684; the weights need not be even
(`P1629.Full.zero` for `P1630.even`), and the discrepancy part of a formula is read too (`P1629.Full.reads`). -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1797

section nearFile
open I01 S03 P872 P873 P875 P865 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
section near
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n k : ℕ} {U V W : Crd}
/-- A formula of depth at most `n` has the value `U.1`, and its first part and discrepancy part together count slots as `U.2`. -/
def Fair (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : ℕ) (U : Crd) : Prop :=
  ∃ e ∈ box1 c.key.schema.first.length c.key.schema.chunks n,
    e.eval (chartCoordinates c.key x P m).Y (chartCoordinates c.key x P m).e = U.1 ∧
    ∀ w ∈ P1629.Full.zero c x P m, P1629.Full.reads e x P m w = U.2 w

def Near (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : ℕ) (U V : Crd) : Prop := Fair c x P m n (U - V)

theorem fair_good {v : ℤ} {f : Weight → ℤ} (h : Good c x P m n v f) : Fair c x P m n (v, f) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  exact ⟨e, box_sub _ _ _ h1, h2, h3⟩

theorem Fair.mono (h : Fair c x P m n U) (hk : n ≤ k) : Fair c x P m k U := by
  obtain ⟨e, h1, h2⟩ := h
  exact ⟨e, box1_mono _ _ hk h1, h2⟩

theorem Fair.add (h : Fair c x P m n U) (h' : Fair c x P m n V) : Fair c x P m (n + 1) (U + V) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  obtain ⟨e', h1', h2', h3'⟩ := h'
  refine ⟨.add e e', Finset.mem_union_right _ (Finset.mem_image.2 ⟨(e, e'), Finset.mem_product.2 ⟨h1, h1'⟩, rfl⟩), ?_, fun w hw => ?_⟩
  · change _ = U.1 + V.1
    rw [← h2, ← h2']; rfl
  · change _ = U.2 w + V.2 w
    rw [← h3 w hw, ← h3' w hw]
    simp only [reads, S12.SlotExpression.compile, LinearMap.add_apply]; ring

theorem Fair.neg (h : Fair c x P m n U) : Fair c x P m (n + 1) (-U) := by
  obtain ⟨e, h1, h2, h3⟩ := h
  refine ⟨.neg e, Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h1)), ?_, fun w hw => ?_⟩
  · change _ = -U.1
    rw [← h2]; rfl
  · change _ = - U.2 w
    rw [← h3 w hw]
    simp only [reads, S12.SlotExpression.compile, LinearMap.neg_apply]; ring

theorem Fair.sub (h : Fair c x P m n U) (h' : Fair c x P m n V) : Fair c x P m (n + 2) (U - V) := by
  rw [sub_eq_add_neg]; exact (h.mono (Nat.le_succ n)).add h'.neg

theorem fair_zero : Fair c x P m n 0 := fair_good (good_zero n)

theorem fair_two : Fair c x P m n (-2, fun _ => 0) := fair_good (good_two n)

theorem fair_one : Fair c x P m n (1, fun _ => 0) := ⟨.unit 1, box1_mono _ _ (Nat.zero_le n) (by simp [box1]), rfl, fun _ _ => rfl⟩

theorem Fair.congr (h : Fair c x P m n U) (h1 : V.1 = U.1) (h2 : ∀ w ∈ P1629.Full.zero c x P m, V.2 w = U.2 w) : Fair c x P m n V := by
  obtain ⟨e, k1, k2, k3⟩ := h
  exact ⟨e, k1, k2.trans h1.symm, fun w hw => (k3 w hw).trans (h2 w hw).symm⟩

theorem Near.mono (h : Near c x P m n U V) (hk : n ≤ k) : Near c x P m k U V := Fair.mono h hk

theorem Near.trans (h : Near c x P m n U V) (h' : Near c x P m n V W) : Near c x P m (n + 1) U W := by
  have := Fair.add h h'
  rwa [sub_add_sub_cancel] at this

theorem Near.symm (h : Near c x P m n U V) : Near c x P m (n + 1) V U := by
  have := Fair.neg h
  rwa [neg_sub] at this

theorem near_of (h1 : U.1 = V.1) (h2 : ∀ w ∈ P1629.Full.zero c x P m, U.2 w = V.2 w) : Near c x P m n U V :=
  fair_zero.congr (by simp [h1]) fun w hw => by simp [h2 w hw]

theorem Near.refl (U : Crd) : Near c x P m n U U := near_of rfl fun _ _ => rfl

/-- The difference is a fair pair, up to its sign. -/
theorem near_add (h : Fair c x P m n W) (h1 : U.1 = V.1 + W.1) (h2 : ∀ w ∈ P1629.Full.zero c x P m, U.2 w = V.2 w + W.2 w) : Near c x P m n U V :=
  h.congr (by simp [h1]) fun w hw => by simp [h2 w hw]

end near
section state
variable {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} {v : ℕ} {U : Crd}
theorem near_turn {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {N : ℕ} (h : z.Valid) {p a : ℕ}
    (hp : z.disk.boundary[p]? = some v) (ha : z.disk.boundary[a]? = some z.frame.active) (hv : Slot z v U)
    (h1 : Fair c x P m N (full z.disk.boundary)) (h2 : Fair c x P m N (crn z.disk.boundary a)) :
    Near c x P m (N + 2) (crn z.disk.boundary p) U := by
  have e : crn z.disk.boundary p - U = crn z.disk.boundary a + (crn z.disk.boundary p - crn z.disk.boundary a - U) := by abel
  unfold Near
  rw [e]
  refine (h2.mono (Nat.le_succ N)).add ?_
  rcases slot_turn h hp ha hv with e | e | e <;> rw [e]
  · simpa using fair_zero
  · simpa using h1.mono (Nat.le_succ N)
  · simpa using h1.neg

end state
end nearFile

section hereFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}
/-- The state at a measured step: active and target slot weigh nothing. -/
theorem here_state (N : Nice c x P m) (H : Here c x P m n T) : ∃ z, mosaicState x n T = some z ∧ z.Valid ∧
    ∀ w ∈ P1629.Full.zero c x P m, w z.frame.active = 0 ∧ w z.frame.target = 0 := by
  have hn := here_named H
  obtain ⟨d, hd⟩ := N.sit.caller hn
  have h0 : 0 < (mosaicTrace x n).length := by
    obtain ⟨l, e, t, -, he, -⟩ := N.sit.flag n hn .zero trivial
    exact List.length_pos_of_mem (List.mem_of_getElem? he)
  obtain ⟨i, r, hi, rfl, h1, h2, hT⟩ := H
  have hv := N.adm.valid i r hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have s1 : mosaicState x r.address (firstAt x P m (reqs c) i) = some z := by
    rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
    · cases r <;> simp [MosaicRequest.isSweep] at h
      rw [firstAt_eq hi]; exact hz
    · obtain ⟨z1, e, k1, -, k3, -⟩ := jump_before hi h hv
      rw [firstAt_eq hi, k1, ← k3, hz]
    · rw [firstAt_eq hi]; exact hz
  have s2 : mosaicState x r.address (lastAt x P m (reqs c) i) = some z' := by
    rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
    · cases r <;> simp [MosaicRequest.isSweep] at h
      rw [lastAt_eq hi]; exact hz'
    · rw [← jump_after N hi h, hz']
    · rw [lastAt_eq hi]; exact hz'
  rcases hT with rfl | rfl
  · exact ⟨z, s1, P1647.valid_state hd h0 s1, fun w hw => even_piece hw hi (.inl hz)⟩
  · exact ⟨z', s2, P1647.valid_state hd h0 s2, fun w hw => even_piece hw hi (.inr hz')⟩

end hereFile

section sideFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}
/-- A designated jump changes one side only. -/
theorem jump_side (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (hn : r.address = n) (hr : r.isJump = true) (s : F14.Side) :
    Near c x P m ((reqs c).length + 3) (sd x n s (lastAt x P m (reqs c) i)) (sd x n s (firstAt x P m (reqs c) i)) := by
  have hM : Moves (reqs c) n i r := ⟨hi, hn, .inr hr⟩
  obtain ⟨H1, H2⟩ := moves_here (x := x) (P := P) (m := m) hM
  obtain ⟨z, hz, vz, az⟩ := here_state N H1
  obtain ⟨w, hw, vw, aw⟩ := here_state N H2
  obtain ⟨d, z', e, hd, hz', he, -⟩ := jump_data N.adm hi hn hr
  have h0 : 0 < (mosaicTrace x n).length := List.length_pos_of_mem (List.mem_of_getElem? he)
  obtain ⟨z', hz', hpe, -, -, hw'⟩ := step_data hd he
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  rw [jump_last N hi hr] at hw ⊢
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  have G := (jump_change N.adm hi hn hr).1
  rw [siz_eq hz, siz_eq hw, P656.valid_perimeter vz, P656.valid_perimeter vw] at G
  rw [sd_eq hz, sd_eq hw]
  -- the other side stays
  have key : ∃ t : F14.Side, ∀ s, s ≠ t → z.frame.sideList s = e.after.frame.sideList s := by
    have hl := hpe.2.2.2.1
    have : ∃ t : F14.Side, ∀ s, s ≠ t → (z.frame.sideList s).length = (e.after.frame.sideList s).length := by
      cases hs : e.step with
      | bridge t j =>
        refine ⟨t, fun s hst => ?_⟩
        rw [hs] at hl
        cases s <;> cases t <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hst <;>
          simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
          obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl
        · exact congrArg S08.SideLengths.left (Option.some.inj hl)
        · exact congrArg S08.SideLengths.right (Option.some.inj hl)
      | face t runs =>
        refine ⟨t, fun s hst => ?_⟩
        rw [hs] at hl
        cases s <;> cases t <;> simp only [ne_eq, not_true_eq_false, reduceCtorEq, not_false_eq_true] at hst <;>
          simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
          obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl
        · exact congrArg S08.SideLengths.left (Option.some.inj hl)
        · exact congrArg S08.SideLengths.right (Option.some.inj hl)
    obtain ⟨t, ht⟩ := this
    exact ⟨t, fun s hs => side_same hd h0 hz hw (ht s hs)⟩
  obtain ⟨t, ht⟩ := key
  by_cases hs : s = t
  swap
  · rw [ht s hs]; exact Near.refl _
  have G' := (fair_good G).mono (Nat.le_succ _)
  subst hs
  refine G'.congr ?_ fun v hv => ?_
  · cases s with
    | left =>
      have h1 : z.frame.right = _ := ht .right (by decide)
      simp [full, S08.SlotFrame.sideList, S08.SideLengths.perimeter, S08.SlotFrame.lengths, h1]
    | right =>
      have h1 : z.frame.left = _ := ht .left (by decide)
      simp [full, S08.SlotFrame.sideList, S08.SideLengths.perimeter, S08.SlotFrame.lengths, h1]
  · dsimp only
    rw [rim_eq hz, rim_eq hw, frame_total vz, frame_total vw, (az v hv).1, (az v hv).2, (aw v hv).1, (aw v hv).2]
    cases s with
    | left =>
      rw [ht .right (by decide)]
      simp [full, S08.SlotFrame.sideList]
    | right =>
      rw [ht .left (by decide)]
      simp [full, S08.SlotFrame.sideList]

theorem sweep_side (N : Nice c x P m) {i t u} (hi : (reqs c)[i]? = some (.sweep n t u)) (s : F14.Side) :
    Near c x P m ((reqs c).length + 3) (sd x n s (lastAt x P m (reqs c) i)) (sd x n s (firstAt x P m (reqs c) i)) := by
  have hv := N.adm.valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have s1 : mosaicState x n (firstAt x P m (reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
  have s2 : mosaicState x n (lastAt x P m (reqs c) i) = some z' := by rw [lastAt_eq hi]; exact hz'
  rw [sd_eq s1, sd_eq s2]
  cases s with
  | left =>
    refine ((fair_good (good_key hi (k := .sweepLeft (sweepRank (reqs c) i)) (by simp [requestCoordinates]) (by simp))).mono (Nat.zero_le _)).congr ?_ fun w _ => ?_
    · simp [mosaicFirstValue, P865.sweep_value hi rfl, MosaicPiece.sideChange, hz, hz', full, S08.SlotFrame.lengths, S08.SlotFrame.sideList]
    · simp [keyCount, sideCount, sweep_value hi rfl, hz, hz', full]
  | right =>
    refine ((fair_good (good_key hi (k := .sweepRight (sweepRank (reqs c) i)) (by simp [requestCoordinates]) (by simp))).mono (Nat.zero_le _)).congr ?_ fun w _ => ?_
    · simp [mosaicFirstValue, P865.sweep_value hi rfl, MosaicPiece.sideChange, hz, hz', full, S08.SlotFrame.lengths, S08.SlotFrame.sideList]
    · simp [keyCount, sideCount, sweep_value hi rfl, hz, hz', full]

theorem move_side (N : Nice c x P m) {i r} (h : Moves (reqs c) n i r) (s : F14.Side) :
    Near c x P m ((reqs c).length + 3) (sd x n s (lastAt x P m (reqs c) i)) (sd x n s (firstAt x P m (reqs c) i)) := by
  obtain ⟨hi, ha, hk | hk⟩ := h
  · cases r <;> simp [MosaicRequest.isSweep] at hk
    subst ha
    exact sweep_side N hi s
  · exact jump_side N hi ha hk s

/-- **Along the pieces.** -/
theorem side_walk (N : Nice c x P m) (H : Here c x P m n T) (s : F14.Side) : Near c x P m (dep c) (sd x n s T) (sd x n s 0) := by
  let R : ℕ → Finset ℕ := fun l => (Finset.range (reqs c).length).filter fun i =>
    (∃ r, Moves (reqs c) n i r) ∧ lastAt x P m (reqs c) i ≤ l
  have key : ∀ l, Here c x P m n l → Near c x P m ((reqs c).length + 3 + (R l).card) (sd x n s l) (sd x n s 0) := by
    intro l
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      intro H
      rcases Nat.eq_zero_or_pos l with rfl | hpos
      · exact Near.refl _
      obtain ⟨i, r, hi, h1, h2⟩ := here_cover N H (l - 1) (by omega)
      have hlast : lastAt x P m (reqs c) i = l := le_antisymm (here_end N H hi (by omega)) (by omega)
      have hlt := moves_lt N.adm hi
      have G := ih (firstAt x P m (reqs c) i) (by omega) (moves_here hi).1
      have hsub : R (firstAt x P m (reqs c) i) ⊂ R l := by
        refine (Finset.ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, ?_, fun h => ?_⟩
        · obtain ⟨a, b, d⟩ := Finset.mem_filter.1 hj
          exact Finset.mem_filter.2 ⟨a, b, by omega⟩
        · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.mp hi.1).1, ⟨r, hi⟩, hlast.le⟩
        · have := (Finset.mem_filter.1 h).2.2; omega
      have hcard := Finset.card_lt_card hsub
      have D := (move_side N hi s).mono (show _ ≤ (reqs c).length + 3 + (R (firstAt x P m (reqs c) i)).card by omega)
      rw [hlast] at D
      exact (D.trans G).mono (by omega)
  refine (key T H).mono (Nat.add_le_add_left ?_ _)
  exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end sideFile

section stepFile
open I01 S03 P872 P873 P875 P1514 P1684 P1629.Full
open P1683 hiding Good even_glued even_piece good_birth good_bridge good_inner good_key good_outer good_slices good_sweep good_terminal good_two good_zero jump_change move_change ring_outer sweep_change terminal_row walk
open P865 hiding reqs
variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l l' : ℕ}
/-- Two measured steps of one caller. -/
theorem side_between (N : Nice c x P m) (H : Here c x P m n l) (H' : Here c x P m n l') (s : F14.Side) :
    Near c x P m (dep c + 2) (sd x n s l') (sd x n s l) :=
  ((side_walk N H' s).mono (Nat.le_succ _)).trans (side_walk N H s).symm

theorem near_sign {k : ℕ} {U V A B : Crd} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (h : Near c x P m k A B) (h1 : (U - V).1 = ε * (A - B).1)
    (h2 : ∀ w ∈ P1629.Full.zero c x P m, (U - V).2 w = ε * (A - B).2 w) : Near c x P m (k + 1) U V := by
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
    (ha : ∀ w ∈ P1629.Full.zero c x P m, w z.frame.active = 0) (hU : Slot z v U) (hr : e.child.boundary[r]? = some v) :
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

end stepFile

end CriticalFK.P1797
