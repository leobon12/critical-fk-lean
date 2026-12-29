import CriticalFK.P1986Defs
import CriticalFK.P1921Desig
import CriticalFK.P1649Child

/-! P1986. Exact facts on one chart: the cuts of one caller and the lengths of its sides at the cuts. -/
noncomputable section
open Set
open scoped Classical NNReal BigOperators
namespace CriticalFK.P1986
open I01 P1402 P1893 P1957
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P965 (IsCut low sideLen low_succ low_self)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

/-- Request number i is a sweep or a designated jump of the caller a, and it goes from the cut t to the cut u. -/
inductive Move (c : FiniteChartCode) (a : S12.Address) (i : ℕ) : MosaicTime → MosaicTime → Prop
  | sweep {t u} : (requests c)[i]? = some (.sweep a t u) → Move c a i t u
  | jump {r} : (requests c)[i]? = some r → r.address = a → r.isJump = true → Move c a i (.beforeJump i) (.afterJump i)

theorem Move.cuts {i t u} (h : Move c a i t u) : IsCut c.key.requests a t ∧ IsCut c.key.requests a u := by
  cases h with
  | sweep h => exact ⟨.sweep_first (List.mem_of_getElem? h), .sweep_last (List.mem_of_getElem? h)⟩
  | jump h h1 h2 => exact ⟨.before h h1 h2, .after h h1 h2⟩

/-- The piece of a designated jump. -/
theorem jump_stp (h : Draft c P m x) {i r} (hr : (requests c)[i]? = some r) (hj : r.isJump = true) :
    stp c P m x r.address (.beforeJump i) = (readMosaicPiece x P (requests c) m i r).first ∧
    stp c P m x r.address (.afterJump i) = (readMosaicPiece x P (requests c) m i r).first + 1 ∧
    (readMosaicPiece x P (requests c) m i r).last = (readMosaicPiece x P (requests c) m i r).first + 1 := by
  have h1 : designatedStep x P (requests c) m r.address i = some _ := P1921.piece_desig (st' h) hr hj
  obtain ⟨e, -, -, h2, -⟩ := (st' h).jump_data hr hj
  refine ⟨?_, ?_, h2⟩
  · simp only [stp, requestStep, h1]; rfl
  · simp only [stp, requestStep, h1]; rfl

/-- The piece of a move goes from cut to cut. -/
theorem move_piece (h : Draft c P m x) {i t u} (hm : Move c a i t u) : ∃ r, (requests c)[i]? = some r ∧ r.address = a ∧
    (r.isSweep = true ∨ r.isJump = true) ∧ (readMosaicPiece x P (requests c) m i r).first = stp c P m x a t ∧
      (readMosaicPiece x P (requests c) m i r).last = stp c P m x a u := by
  cases hm with
  | sweep h1 => exact ⟨_, h1, rfl, .inl rfl, rfl, rfl⟩
  | jump h1 h2 h3 =>
    subst h2
    obtain ⟨e1, e2, e3⟩ := jump_stp h h1 h3
    exact ⟨_, h1, rfl, .inr h3, e1.symm, e3.trans e2.symm⟩

theorem move_lt (h : Draft c P m x) {i t u} (hm : Move c a i t u) :
    stp c P m x a t < stp c P m x a u ∧ stp c P m x a u ≤ (mosaicTrace x a).length := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := move_piece h hm
  subst h2
  refine ⟨?_, by rw [← h5]; exact (st' h).last_le h1 (by rintro t u rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h3)⟩
  rcases h3 with h3 | h3
  · have := P1302.sweep_facts h.1 (P1598.pc_mem (c := c) h1) (by rw [P562.readMosaicPiece_request]; exact h3)
    rw [← h4, ← h5]; exact this.1
  · obtain ⟨-, -, e3⟩ := jump_stp h h1 h3
    rw [← h4, ← h5, e3]; exact Nat.lt_succ_self _

/-- **Every cut which is not the start is the end of a move.** -/
theorem cut_prev (h : Draft c P m x) {t} (ht : IsCut c.key.requests a t) (h0 : 0 < stp c P m x a t) :
    ∃ i l u, Move c a i l u ∧ stp c P m x a u = stp c P m x a t := by
  have key : ∀ {i r}, (requests c)[i]? = some r → r.address = a → 0 < (readMosaicPiece x P (requests c) m i r).first →
      ∃ i' l u, Move c a i' l u ∧ stp c P m x a u = (readMosaicPiece x P (requests c) m i r).first := by
    intro i r hr ha hp
    obtain ⟨q, hq, h1, h2, h3⟩ := (st' h).nogap _ (P1598.pc_mem (c := c) hr) hp
    obtain ⟨j, r', hj, rfl, hr'⟩ := P1598.mem_pc (c := c) hq
    rw [hr', P562.readMosaicPiece_request, ha] at h1
    rw [hr'] at h2
    rcases h2 with h2 | h2
    · cases r' <;> simp [MosaicRequest.isSweep] at h2
      obtain rfl : _ = a := h1
      exact ⟨j, _, _, .sweep hj, h3⟩
    · refine ⟨j, _, _, .jump hj h1 h2, ?_⟩
      subst h1
      obtain ⟨-, e2, e3⟩ := jump_stp h hj h2
      exact e2.trans (e3.symm.trans h3)
  cases ht with
  | start => exact absurd h0 (by simp [stp, requestStep])
  | sweep_first h1 =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    exact key hi rfl h0
  | sweep_last h1 =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    exact ⟨i, _, _, .sweep hi, rfl⟩
  | stop h1 =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h1
    exact key hi rfl h0
  | before h1 h2 h3 =>
    subst h2
    obtain ⟨e1, -⟩ := jump_stp h h1 h3
    rw [e1] at h0 ⊢
    exact key h1 rfl h0
  | after h1 h2 h3 => exact ⟨_, _, _, .jump h1 h2 h3, rfl⟩

/-- **No cut lies inside a move.** -/
theorem cut_out (h : Draft c P m x) {i l u t} (hm : Move c a i l u) (ht : IsCut c.key.requests a t) :
    stp c P m x a t ≤ stp c P m x a l ∨ stp c P m x a u ≤ stp c P m x a t := by
  by_contra hn
  push Not at hn
  obtain ⟨i', l', u', hm', hu⟩ := cut_prev h ht (by omega)
  have h1 := (move_lt h hm').1
  obtain ⟨r, a1, a2, a3, a4, a5⟩ := move_piece h hm
  obtain ⟨r', b1, b2, b3, b4, b5⟩ := move_piece h hm'
  by_cases hi : i = i'
  · subst hi
    obtain rfl := Option.some.inj (a1.symm.trans b1)
    omega
  have hs := (adm' h).separate i r i' r' a1 b1 hi
  have e1 : ∀ {j q}, (requests c)[j]? = some q → q.isJump = true → (readMosaicPiece x P (requests c) m j q).last =
      (readMosaicPiece x P (requests c) m j q).first + 1 := fun h2 h3 => (jump_stp h h2 h3).2.2
  have a6 := e1 a1
  have b6 := e1 b1
  unfold MosaicPiece.Separate at hs
  rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request] at hs
  cases r <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_self, false_or, or_false] at a3 <;>
    cases r' <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_self, false_or, or_false] at b3 <;>
      simp only [MosaicRequest.isJump, forall_const] at a6 b6 <;>
      rcases hs (a2.trans b2.symm) with g | g | ⟨k1, k2, g, -⟩ <;> first | omega | exact absurd k1 (by simp [MosaicRequest.isJump]) | exact absurd k2 (by simp [MosaicRequest.isJump])

/-! Lengths. -/

/-- One step of a caller. -/
theorem side_step {l : ℕ} {e} (he : (mosaicTrace x a)[l]? = some e) (s : F14.Side) :
    (sideLen x a (l + 1) s : ℤ) = sideLen x a l s + if e.step.side = s then e.step.increment else 0 := by
  obtain ⟨d, hd⟩ := P1118.caller_of_trace he
  obtain ⟨z, hz, hv, -, -, hz'⟩ := P872.step_data hd he
  have hl := hv.2.2.2.1
  have e1 : ∀ w : PeelState (ST1.representative x.2.1.1.1), ((w.frame.sideList s).length : ℤ) = w.frame.lengths.get s := by intro w; cases s <;> rfl
  rw [P1649.sideLen_eq hz, P1649.sideLen_eq hz', e1, e1]
  generalize e.after.frame.lengths = b at hl
  generalize z.frame.lengths = b' at hl
  cases hs : e.step with
  | bridge σ k =>
    rw [hs] at hl
    simp only [S08.lengthStep] at hl
    obtain ⟨h0, hl⟩ := Option.ite_none_right_eq_some.mp hl
    rw [← Option.some.inj hl]
    cases σ <;> cases s <;> simp [S08.SideLengths.get, S08.SideLengths.set, F14.Step.side, F14.Step.increment] at h0 ⊢ <;> omega
  | face σ runs =>
    rw [hs] at hl
    simp only [S08.lengthStep] at hl
    obtain ⟨h0, hl⟩ := Option.ite_none_right_eq_some.mp hl
    rw [← Option.some.inj hl]
    cases σ <;> cases s <;> simp [S08.SideLengths.get, S08.SideLengths.set, F14.Step.side, F14.Step.increment] at h0 ⊢ <;> omega

theorem ix_inj {s s' : F14.Side} : ix s = ix s' ↔ s = s' := by cases s <;> cases s' <;> simp [ix]

/-- The word of a sweep and the lengths along the sweep. -/
theorem sweep_lengths (h : Draft c P m x) {i t u} (hi : (requests c)[i]? = some (.sweep a t u)) :
    (keyWord c (keyOf c P m x) (sweepRank (requests c) i)).length = stp c P m x a u - stp c P m x a t ∧
    ∀ k ≤ stp c P m x a u - stp c P m x a t, ∀ s, (sideLen x a (stp c P m x a t + k) s : ℤ) =
      sideLen x a (stp c P m x a t) s + pz (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix s) k := by
  have hw : keyWord c (keyOf c P m x) (sweepRank (requests c) i) =
      (((mosaicTrace x a).drop (stp c P m x a t)).take (stp c P m x a u - stp c P m x a t)).map fun e => S08.forgetStep e.step :=
    P1960.word_eq (c := c) (x := x) (P := P) (m := m) hi
  have hlt := move_lt h (Move.sweep hi)
  have hlen : (keyWord c (keyOf c P m x) (sweepRank (requests c) i)).length = stp c P m x a u - stp c P m x a t := by
    rw [hw, List.length_map, List.length_take, List.length_drop]; omega
  refine ⟨hlen, fun k => ?_⟩
  induction k with
  | zero => intro _ s; simp [pz]
  | succ k ih =>
    intro hk s
    have hk' : stp c P m x a t + k < (mosaicTrace x a).length := by omega
    have he := List.getElem?_eq_getElem hk'
    rw [← Nat.add_assoc, side_step he, ih (by omega)]
    have h1 : (keyWord c (keyOf c P m x) (sweepRank (requests c) i))[k]? = some (S08.forgetStep (mosaicTrace x a)[stp c P m x a t + k].step) := by
      rw [hw, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, he]; rfl
    obtain ⟨h2, h3⟩ := List.getElem?_eq_some_iff.1 h1
    have h4 : pz (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix s) (k + 1) =
        pz (keyWord c (keyOf c P m x) (sweepRank (requests c) i)) (ix s) k +
          if (mosaicTrace x a)[stp c P m x a t + k].step.side = s then (mosaicTrace x a)[stp c P m x a t + k].step.increment else 0 := by
      unfold pz
      rw [List.take_succ_eq_append_getElem h2, List.map_append, List.sum_append, h3]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, S08.forgetStep, ix_inj]
    rw [h4]; ring

end CriticalFK.P1986
