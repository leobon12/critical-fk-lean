import CriticalFK.P1684Here

/-! P1684: the two sides of a caller along its pieces: between two measured steps length and weight of each side change by fair amounts. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}

/-- Length and weight of one side. -/
def sd (x : PalmSample) (n : S12.Address) (s : F14.Side) (l : ℕ) : Crd :=
  ((mosaicState x n l).map fun z => full (z.frame.sideList s)).getD 0

theorem sd_eq {s l z} (h : mosaicState x n l = some z) : sd x n s l = full (z.frame.sideList s) := by simp [sd, h]

theorem side_same {s l z w} {d} (hc : mosaicCaller x n = some d) (h0 : 0 < (mosaicTrace x n).length) (hz : mosaicState x n l = some z) (hw : mosaicState x n (l + 1) = some w)
    (h : (z.frame.sideList s).length = (w.frame.sideList s).length) : z.frame.sideList s = w.frame.sideList s := by
  have hlow : P965.low x n l (l + 1) s = (w.frame.sideList s).length := by
    rw [P965.low_succ le_rfl, P965.low_self, P1647.sideLen_eq hz, P1647.sideLen_eq hw, h, min_self]
  refine List.ext_getElem? fun i => ?_
  rcases lt_or_ge i (w.frame.sideList s).length with hi | hi
  · have h1 := List.getElem?_eq_getElem (h ▸ hi : i < (z.frame.sideList s).length)
    rw [h1, P1647.side_new hc h0 (Nat.le_succ l) hz hw h1 (by rw [hlow]; exact hi)]
  · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi)]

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

/-- Depth of the change of a side from the birth. -/
def dep (c : FiniteChartCode) : ℕ := (reqs c).length + 3 + (reqs c).length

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

end CriticalFK.P1684
