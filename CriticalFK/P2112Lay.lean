import CriticalFK.P2112Ring

/-! P2112, part 4: the pieces of y are valid. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2112
open I01 S03 P873 P865 P1995
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_get pc_mem mem_pc)
open P2070 (form_get form_symm form_address)

variable {c c' : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem Names.root_mem {c c' : FiniteChartCode} (N : Names c c') (h : [0] ∈ callers c) : [0] ∈ callers c' := by
  obtain ⟨i, r, n, hi, hn, he, -⟩ := mem_take h
  obtain ⟨r', hi', -, -, hl⟩ := form_get N.form hi
  have h1 : r.address.head? = some 0 := by
    cases hc : r.address with
    | nil => rw [hc] at he; simp at he
    | cons d l =>
      cases n with
      | zero => simp at he
      | succ n => rw [hc, List.take_succ_cons, List.cons.injEq] at he; simp [← he.1]
  have h2 := (N.root i r r' hi hi').1 h1
  have h3 : r'.address.take 1 = [0] := by
    cases hc : r'.address with
    | nil => rw [hc] at h2; cases h2
    | cons d l => rw [hc] at h2; simpa using h2
  exact h3 ▸ take_mem hi' (.inl one_pos) (by cases hc : r'.address with
    | nil => rw [hc] at h2; cases h2
    | cons d l => simp)

namespace Pair
variable (Q : Pair c P m x c' P' m' y)
include Q

/-- There is a central slice. -/
theorem some_central : ∃ (i : ℕ) (t u t' u' : MosaicTime), (rq c)[i]? = some (.central t u) ∧ (rq c')[i]? = some (.central t' u') := by
  obtain ⟨d, hd⟩ := Q.st.caller Q.redx
  obtain ⟨pair, hp⟩ := cut_of hd
  obtain ⟨k, -⟩ := (central_panel hp).2.2.1 0 Q.bluex
  obtain ⟨j, hj, -⟩ := central_full Q.adm hp k
  obtain ⟨t, u, hj⟩ := mem_centrals.1 hj
  obtain ⟨r', hj', h, -⟩ := form_get Q.form hj
  cases r' <;> first | exact h.elim | exact ⟨j, t, u, _, _, hj, hj'⟩

theorem nil_y : [] ∈ callers c' := by
  obtain ⟨i, _, _, _, _, -, hi⟩ := Q.some_central
  exact P1983.address_mem hi

/-- The terminal of a caller of a request. -/
theorem stop_of {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') : ∃ (j : ℕ) (t t' : MosaicTime), (rq c)[j]? = some (.terminal r.address t) ∧ (rq c')[j]? = some (.terminal r'.address t') := by
  obtain ⟨t, ht⟩ := Q.st.closed.1 _ (P1983.address_mem hi)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht
  have hj : (rq c)[j]? = some _ := hj
  obtain ⟨s', hj', h, -⟩ := form_get Q.form hj
  have ha := (Q.addr hi hi' hj hj').2 rfl
  cases s' with
  | terminal b t' =>
    have ha : r'.address = b := ha
    exact ⟨j, t, t', hj, ha ▸ hj'⟩
  | _ => exact h.elim

theorem first_len {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hS : r.isSweep = true) :
    (pc c' y P' m' i r').last ≤ (mosaicTrace y r'.address).length := by
  obtain ⟨j, t, t', hj, hj'⟩ := Q.stop_of hi hi'
  have hne : i ≠ j := by
    rintro rfl
    rw [Option.some.inj (hi.symm.trans hj)] at hS
    cases hS
  have hs := Q.adm.separate i _ j _ hi hj hne
  have hs : (pc c x P m i r).last ≤ (pc c x P m j (.terminal r.address t)).first := by
    unfold MosaicPiece.Separate at hs
    rw [pc_request, pc_request] at hs
    cases r <;> first | (cases hS; done) | (dsimp only at hs; exact hs rfl)
  exact ((Q.ord hi hi' hj hj' (sweep_moves hS) rfl rfl).2.2.1.1 hs).trans (Q.stop j _ _ hj')

theorem caller_y {i : ℕ} {r' : MosaicRequest} (hi' : (rq c')[i]? = some r') : ∃ d, mosaicCaller y r'.address = some d := by
  obtain ⟨d, hd, -⟩ := Q.live _ (P1983.address_mem hi')
  exact ⟨d, hd⟩

theorem state_y {i : ℕ} {r' : MosaicRequest} (hi' : (rq c')[i]? = some r') {l : ℕ} (hl : l ≤ (mosaicTrace y r'.address).length) : (mosaicState y r'.address l).isSome = true := by
  obtain ⟨d, hd⟩ := Q.caller_y hi'
  exact state_some hd hl

theorem time_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') {t t' : MosaicTime} (hT : SameTime t t') (ht' : t' ∈ r'.times)
    (h : ValidTime x P (rq c) m r.address t) : ValidTime y P' (rq c') m' r'.address t' := by
  refine ⟨Q.inter _ (List.mem_of_getElem? hi') t' ht', ?_, fun j hj => ?_⟩
  · rintro rfl; cases t <;> first | exact hT.elim | exact h.2.1 rfl
  have h0 : t = .beforeJump j ∨ t = .afterJump j := by
    rcases hj with rfl | rfl <;> cases t <;> first | exact hT.elim | (cases hT; simp)
  have h1 := h.2.2 j h0
  obtain ⟨s, hs, hk, ha⟩ : ∃ s, (rq c)[j]? = some s ∧ s.isJump = true ∧ s.address = r.address := by
    unfold designatedStep at h1
    dsimp only at h1
    cases hs : (rq c)[j]? with
    | none => simp [hs] at h1
    | some s =>
      refine ⟨s, rfl, ?_⟩
      rw [hs] at h1
      cases s <;> simp only [Option.isSome_none, Bool.false_eq_true] at h1 <;>
        (split_ifs at h1 with h2 <;> first | exact ⟨rfl, h2⟩ | cases h1)
  obtain ⟨s', hs', -⟩ := form_get Q.form hs
  rw [← (Q.addr hs hs' hi hi').2 ha, Q.jump_y hs hs' hk]; rfl

/-- The mark at the end of a slice of y is at most 1. -/
theorem unit_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hC : r.isChunk = true) {u u' : MosaicTime}
    (hu : SameTime u u') (hm : u ∈ r.times) (hj : u'.isJumpCut = false) (h1 : mosaicTime m u ≤ 1)
    (hx : (pc c x P m i r).outerStop = ⌊(ringOf (pc c x P m i r) : ℝ) * mosaicTime m u⌋₊)
    (hy : (pc c' y P' m' i r').outerStop = ⌊(ringOf (pc c' y P' m' i r') : ℝ) * mosaicTime m' u'⌋₊) : mosaicTime m' u' ≤ 1 := by
  cases u' with
  | start => exact zero_le_one
  | stop => exact le_rfl
  | beforeJump => cases hj
  | afterJump => cases hj
  | mark lo hi0 k =>
    cases u with
    | mark lo' hi1 k' =>
      have h2 : mosaicTime m (.mark lo' hi1 k') < 1 := lt_of_le_of_ne h1 (Q.one r (List.mem_of_getElem? hi) _ _ _ hm)
      obtain ⟨h3, h4⟩ := Q.slice_x hi hC
      have h5 : (pc c x P m i r).outerStop ≠ ringOf (pc c x P m i r) := by
        intro h
        exact h2.ne (P1983.time_one (R := ringOf (pc c x P m i r)) (by omega) h1 (by rw [← hx, h]))
      have h6 := mt (Q.ends_y hi hi' hC).2.2 h5
      have h7 := lt_of_le_of_ne (Q.slice_y hi hi' hC).2 h6
      rw [hy] at h7
      by_contra! h8
      have h9 : (ringOf (pc c' y P' m' i r') : ℝ) ≤ ringOf (pc c' y P' m' i r') * mosaicTime m' (.mark lo hi0 k) := le_mul_of_one_le_right (Nat.cast_nonneg _) h8.le
      exact absurd (Nat.le_floor h9) (not_le.2 h7)
    | _ => exact hu.elim

theorem valid_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') : (pc c' y P' m' i r').Valid P' (rq c') m' := by
  have hv := Q.adm.valid i r hi
  have hm' := List.mem_of_getElem? hi'
  have hP0 : 0 < P' := by linarith [Q.scale]
  have h0 := Q.state_y hi' (Nat.zero_le _)
  have hf := (Q.form.form i r r' hi hi').1
  have jp : r.isJump = true → ∀ ε, r' = .bridge r'.address ε ∨ r' = .face r'.address ε ∨ (∃ t u, r' = .chunk r'.address ε t u) → 0 < ε := by
    intro _ ε h
    refine Q.pos r' hm' r'.address ε ?_
    rcases h with h | h | ⟨t, u, h⟩ <;> rw [h] <;> simp [MosaicRequest.address]
  cases r with
  | fresh a =>
    cases r' with
    | fresh a' =>
      obtain ⟨-, -, -, d, hd, hf, -, -, s, hs, h1, h2, h3, h4⟩ := hv
      obtain ⟨d', hd'⟩ := Q.caller_y hi'
      have h5 := Q.fresh i _ _ hi hi'
      simp only [P866.freshAt, MosaicRequest.address] at h5 hd'
      rw [hd, hd', Option.map_some, Option.map_some, hf] at h5
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hs
      obtain ⟨s', hj', h6, -⟩ := form_get Q.form hj
      have h7 := (Q.addr hj hj' hi hi').2 h1
      refine ⟨hP0, h0, h0, d', hd', (Option.some.inj h5).symm, (Q.seeds _).1, (Q.seeds _).2, s', List.mem_of_getElem? hj', h7, ?_, ?_, ?_⟩
      · rintro rfl
        cases s <;> first | exact h6.elim | exact h2 (congrArg _ h1)
      · rintro rfl
        cases s with
        | terminal b t => cases t <;> first | exact h6.elim | exact h3 (by rw [← h1]; rfl)
        | _ => exact h6.elim
      · rintro t u rfl
        cases s <;> first | exact h6.elim | exact h4 _ _ rfl
    | _ => exact hf.elim
  | sweep a t u =>
    cases r' with
    | sweep a' t' u' =>
      obtain ⟨-, -, -, h1, h2, h3, -⟩ := hv
      have hl : (pc c' y P' m' i (.sweep a' t' u')).last ≤ (mosaicTrace y a').length := Q.first_len hi hi' rfl
      have hlt : (pc c' y P' m' i (.sweep a' t' u')).first < (pc c' y P' m' i (.sweep a' t' u')).last := by
        rw [← not_le]
        exact fun h => absurd ((Q.ord hi hi' hi hi' rfl rfl rfl).2.2.1.2 h) (not_le.2 h3)
      refine ⟨hP0, Q.state_y hi' (hlt.le.trans hl), Q.state_y hi' hl, Q.time_y hi hi' hf.1 (by simp [MosaicRequest.times]) h1, Q.time_y hi hi' hf.2 (by simp [MosaicRequest.times]) h2, hlt, ?_⟩
      change (((mosaicTrace y a').drop (pc c' y P' m' i (.sweep a' t' u')).first).take ((pc c' y P' m' i (.sweep a' t' u')).last - (pc c' y P' m' i (.sweep a' t' u')).first)).length = _
      rw [List.length_take, List.length_drop]
      exact min_eq_left (by omega)
    | _ => exact hf.elim
  | terminal a t =>
    cases r' with
    | terminal a' t' =>
      obtain ⟨-, -, -, h1, h2⟩ := hv
      have hl := Q.stop i a' t' hi'
      refine ⟨hP0, Q.state_y hi' hl, Q.state_y hi' hl, Q.time_y hi hi' hf (by simp [MosaicRequest.times]) h1, fun h => ?_⟩
      have h3 := h2 (by rintro rfl; cases t' <;> first | exact hf.elim | exact h rfl)
      exact Nat.pos_of_ne_zero fun h4 => h3.ne' ((Q.first_zero hi hi' rfl).2 h4)
    | _ => exact hf.elim
  | central t u =>
    cases r' with
    | central t' u' =>
      obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, -⟩ := hv
      obtain ⟨h7, h8⟩ := Q.slice_y hi hi' rfl
      rw [ring_central] at h8
      have j1 : t'.isJumpCut = false := by cases t <;> cases t' <;> first | rfl | exact hf.1.elim | cases h3
      have j2 : u'.isJumpCut = false := by cases u <;> cases u' <;> first | rfl | exact hf.2.elim | cases h4
      have i1 := Q.inter _ hm' t' (by simp [MosaicRequest.times])
      exact ⟨hP0, h0, h0, i1, Q.inter _ hm' u' (by simp [MosaicRequest.times]), j1, j2, P1983.nonneg i1,
        Q.unit_y hi hi' rfl hf.2 (by simp [MosaicRequest.times]) j2 h6 (by rw [ring_central]; rfl) (by rw [ring_central]; rfl), h7, h8⟩
    | _ => exact hf.elim
  | bridge a ε =>
    cases r' with
    | bridge a' ε' =>
      obtain ⟨e, h1, -, -, he, hb, haf, -⟩ := P1983.jump_of hi' rfl (Q.jump_y hi hi' rfl)
      unfold MosaicPiece.Valid
      rw [pc_request]
      exact ⟨hP0, hb ▸ Q.state_y hi' (List.getElem?_eq_some_iff.1 h1).1.le, haf ▸ rfl, jp rfl ε' (.inl rfl), he ▸ rfl⟩
    | _ => exact hf.elim
  | face a ε =>
    cases r' with
    | face a' ε' =>
      obtain ⟨e, h1, -, -, he, hb, haf, -⟩ := P1983.jump_of hi' rfl (Q.jump_y hi hi' rfl)
      unfold MosaicPiece.Valid
      rw [pc_request]
      exact ⟨hP0, hb ▸ Q.state_y hi' (List.getElem?_eq_some_iff.1 h1).1.le, haf ▸ rfl, jp rfl ε' (.inr (.inl rfl)), he ▸ rfl⟩
    | _ => exact hf.elim
  | chunk a ε t u =>
    cases r' with
    | chunk a' ε' t' u' =>
      obtain ⟨e, h1, -, -, he, hb, haf, h2⟩ := P1983.jump_of hi' rfl (Q.jump_y hi hi' rfl)
      obtain ⟨ex, -, -, -, -, -, -, h2x⟩ := P1983.jump_of hi rfl (Q.jump_x hi rfl)
      rcases h2 with ⟨-, h⟩ | ⟨s, runs, hs, -, -, h2⟩
      · cases h
      rcases h2x with ⟨-, h⟩ | ⟨sx, runsx, -, -, -, h2x⟩
      · cases h
      obtain ⟨-, o1, o2⟩ := h2 _ _ _ _ rfl
      obtain ⟨-, o3, o4⟩ := h2x _ _ _ _ rfl
      obtain ⟨h7, h8⟩ := Q.slice_y hi hi' rfl
      have ry : ringOf (pc c' y P' m' i (.chunk a' ε' t' u')) = runs.length := by unfold ringOf; rw [pc_request]; exact o2
      have rx : ringOf (pc c x P m i (.chunk a ε t u)) = runsx.length := by unfold ringOf; rw [pc_request]; exact o4
      unfold MosaicPiece.Valid at hv ⊢
      rw [request_eq] at hv
      rw [pc_request]
      obtain ⟨-, -, -, -, -, -, h3, h4, -, h6, -⟩ := hv
      have j1 : t'.isJumpCut = false := by cases t <;> cases t' <;> first | rfl | exact hf.1.elim | cases h3
      have j2 : u'.isJumpCut = false := by cases u <;> cases u' <;> first | rfl | exact hf.2.elim | cases h4
      have i1 := Q.inter _ hm' t' (by simp [MosaicRequest.times])
      exact ⟨hP0, hb ▸ Q.state_y hi' (List.getElem?_eq_some_iff.1 h1).1.le, haf ▸ rfl, jp rfl ε' (.inr (.inr ⟨_, _, rfl⟩)), i1, Q.inter _ hm' u' (by simp [MosaicRequest.times]), j1, j2,
        P1983.nonneg i1, Q.unit_y hi hi' rfl hf.2 (by simp [MosaicRequest.times]) j2 h6 (by rw [rx]; exact o3) (by rw [ry]; exact o1), h7, he ▸ rfl,
        e, he ▸ List.mem_singleton_self _, s, runs, hs, ry ▸ h8⟩
    | _ => exact hf.elim

end Pair
end CriticalFK.P2112
