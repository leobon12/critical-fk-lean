import CriticalFK.P2112Pair

/-! P2112, part 2: births and the order of the ends of the pieces go over from x to y. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P2112
open I01 S03 P873 P865 P1995
open P1302 (callers childStep)
open P1598 (rq pc pc_request pc_get pc_mem mem_pc)
open P2069 (Stage SameClock)
open P2070 (form_get form_symm form_address)

/-! ### Pieces -/
section
variable {c c' : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

theorem st_first {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : Stage.first ⟨x,P,c.key.requests,m⟩ i = (pc c x P m i r).first := by
  simp only [Stage.first, Stage.piece, pc_get hi, Option.map_some, Option.getD_some]
theorem st_last {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : Stage.last ⟨x,P,c.key.requests,m⟩ i = (pc c x P m i r).last := by
  simp only [Stage.last, Stage.piece, pc_get hi, Option.map_some, Option.getD_some]
theorem st_slice {i : ℕ} {r : MosaicRequest} (b : Bool) (hi : (rq c)[i]? = some r) : Stage.slice ⟨x,P,c.key.requests,m⟩ i b = if b then (pc c x P m i r).outerStop else (pc c x P m i r).outerStart := by
  simp only [Stage.slice, Stage.piece, pc_get hi, Option.map_some, Option.getD_some]
theorem st_addr {i : ℕ} {r : MosaicRequest} (n : ℕ) (hi : (rq c)[i]? = some r) : Stage.addr ⟨x,P,c.key.requests,m⟩ i n = r.address.take n := by
  have h : Stage.req ⟨x,P,c.key.requests,m⟩ i = some r := hi
  simp only [Stage.addr, h, Option.map_some, Option.getD_some]

/-- Number of outer bases of the ring of a slice. -/
def ringOf (p : MosaicPiece x) : ℕ := match p.request with | .face _ _ => p.outerStop | _ => (P1302.place p).2
theorem st_ring {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) : Stage.ring ⟨x,P,c.key.requests,m⟩ i = ringOf (pc c x P m i r) := by
  simp only [Stage.ring, Stage.piece, pc_get hi, Option.map_some, Option.getD_some]; rfl

namespace Pair
variable (Q : Pair c P m x c' P' m' y)
include Q

theorem names : Names c c' := ⟨Q.form, Q.root⟩
theorem adm : Adm x P (rq c) m := Q.st.adm

theorem back {i : ℕ} {r' : MosaicRequest} (hi : (rq c')[i]? = some r') : ∃ r, (rq c)[i]? = some r ∧ SameRequest r r' := by
  obtain ⟨r, h1, h2, -⟩ := form_get (form_symm Q.form) hi
  exact ⟨r, h1, P2070.sameRequest_symm h2⟩

theorem addr {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s') :
    r'.address = s'.address ↔ r.address = s.address := form_address Q.form hi hj hi' hj'

/-- The ends of two pieces of one caller have the same order. -/
theorem ord {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s')
    (hr : P866.moves r = true) (hs : P866.moves s = true) (ha : r.address = s.address) :
    ((pc c x P m i r).first ≤ (pc c x P m j s).first ↔ (pc c' y P' m' i r').first ≤ (pc c' y P' m' j s').first) ∧
    ((pc c x P m i r).first ≤ (pc c x P m j s).last ↔ (pc c' y P' m' i r').first ≤ (pc c' y P' m' j s').last) ∧
    ((pc c x P m i r).last ≤ (pc c x P m j s).first ↔ (pc c' y P' m' i r').last ≤ (pc c' y P' m' j s').first) ∧
    ((pc c x P m i r).last ≤ (pc c x P m j s).last ↔ (pc c' y P' m' i r').last ≤ (pc c' y P' m' j s').last) := by
  have h := Q.clock.order i j r s hi hj hr hs ha
  rwa [st_first hi, st_first hi', st_last hi, st_last hi', st_first hj, st_first hj', st_last hj, st_last hj'] at h

theorem first_eq {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s')
    (hr : P866.moves r = true) (hs : P866.moves s = true) (ha : r.address = s.address) :
    (pc c x P m i r).first = (pc c x P m j s).first ↔ (pc c' y P' m' i r').first = (pc c' y P' m' j s').first := by
  rw [le_antisymm_iff, le_antisymm_iff, (Q.ord hi hi' hj hj' hr hs ha).1, (Q.ord hj hj' hi hi' hs hr ha.symm).1]

theorem last_first {i j : ℕ} {r r' s s' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hj : (rq c)[j]? = some s) (hj' : (rq c')[j]? = some s')
    (hr : P866.moves r = true) (hs : P866.moves s = true) (ha : r.address = s.address) :
    (pc c x P m i r).last = (pc c x P m j s).first ↔ (pc c' y P' m' i r').last = (pc c' y P' m' j s').first := by
  rw [le_antisymm_iff, le_antisymm_iff, (Q.ord hi hi' hj hj' hr hs ha).2.2.1, (Q.ord hj hj' hi hi' hs hr ha.symm).2.1]

theorem first_zero {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hr : P866.moves r = true) :
    (pc c x P m i r).first = 0 ↔ (pc c' y P' m' i r').first = 0 := by
  have h := (Q.clock.zero i r hi hr).1
  rwa [st_first hi, st_first hi'] at h

/-- **Births.** A child leaves at the first step of a piece of its mother in x iff in y. -/
theorem born {a a' : S12.Address} {s s' j n : ℕ} {t t' : MosaicRequest} (K : Kids c c' a s a' s' j n t t') {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hr : P866.moves r = true) (ha : r.address = a) :
    childStep x (child a s) = some (pc c x P m i r).first ↔ childStep y (child a' s') = some (pc c' y P' m' i r').first := by
  have h0 : Stage.addr ⟨x,P,c.key.requests,m⟩ j (n+1) ≠ [0] := by
    rw [st_addr _ K.get, ← K.kid]; exact (P1596.child_ne a s).2
  obtain ⟨l, l', h1, h2, h3⟩ := Q.clock.births j t n K.get K.lt h0
  rw [st_addr _ K.get, ← K.kid] at h1
  rw [st_addr _ K.get', ← K.kid'] at h2
  obtain ⟨h4, h5, -⟩ := h3 i r hi hr (by rw [st_addr _ K.get, ← K.up]; exact ha)
  rw [st_first hi, st_first hi'] at h4 h5
  change childStep x _ = some l at h1
  change childStep y _ = some l' at h2
  rw [h1, h2, Option.some.injEq, Option.some.injEq, le_antisymm_iff, le_antisymm_iff, h4, h5]

theorem jump_x {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) : designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first := by
  have := (jump_step hi hr (Q.adm.valid i r hi)).1
  rwa [firstAt_eq hi] at this

/-- All designated jumps of y exist. -/
theorem jump_y {i : ℕ} {r r' : MosaicRequest} (hi : (rq c)[i]? = some r) (hi' : (rq c')[i]? = some r') (hr : r.isJump = true) :
    designatedStep y P' (rq c') m' r'.address i = some (pc c' y P' m' i r').first := by
  have h := (Q.clock.jumps i r hi hr).2
  have hr' : r'.isJump = true := by rw [P2070.SR.jump (Q.form.form i r r' hi hi').1]; exact hr
  simp only [Stage.piece, pc_get hi', Option.bind_some] at h
  have key : ∀ ε f k, (mosaicJump y r'.address P' ε f k).isSome = true → ∃ l, (mosaicJumpIndices y r'.address P' ε f)[k]? = some l := by
    intro ε f k h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨l, h1, -⟩ := Option.bind_eq_some_iff.mp hp
    exact ⟨l, h1⟩
  have hex : ∃ l, designatedStep y P' (rq c') m' r'.address i = some l := by
    cases r' with
    | bridge a ε =>
      cases hJ : mosaicJump y a P' ε false (m'.2[i]?.getD 0) with
      | none => simp [readMosaicPiece, MosaicRequest.address, hJ] at h
      | some q =>
        obtain ⟨l, hl⟩ := key ε false _ (by rw [MosaicRequest.address, hJ]; rfl)
        exact ⟨l, by simpa only [designatedStep, hi', MosaicRequest.address, ite_true] using hl⟩
    | face a ε | chunk a ε t u =>
      cases hJ : mosaicJump y a P' ε true (m'.2[i]?.getD 0) with
      | none => simp [readMosaicPiece, MosaicRequest.address, hJ] at h
      | some q =>
        obtain ⟨l, hl⟩ := key ε true _ (by rw [MosaicRequest.address, hJ]; rfl)
        exact ⟨l, by simpa only [designatedStep, hi', MosaicRequest.address, ite_true] using hl⟩
    | _ => cases hr'
  obtain ⟨l, hl⟩ := hex
  obtain ⟨e, -, h1, -⟩ := P1983.jump_of hi' hr' hl
  exact hl.trans (congrArg some h1.symm)

/-! ### Births -/

theorem kid_x {a : S12.Address} {s : ℕ} (h : child a s ∈ callers c) : ∃ i r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧
    childStep x (child a s) = some (pc c x P m i r).first := by
  have hn := P1596.child_ne a s
  obtain ⟨d, hd⟩ := Q.st.caller h
  obtain ⟨l, e, h1, -⟩ := P1597.childStep_child hd
  have ha : a ∈ callers c := P1983.up_mem (.single ⟨s, rfl⟩) h
  obtain ⟨i, r, hi, hr, ha, hf⟩ := (Q.st.entered_iff (a := a) ha).1 (P1596.mem_entered.2 ⟨_, h, ⟨hn.1, hn.2, P1596.child_drop a s⟩, h1⟩)
  exact ⟨i, r, hi, hr, ha, by rw [h1]; exact congrArg some hf.symm⟩

theorem closed_x {i : ℕ} {r : MosaicRequest} (hi : (rq c)[i]? = some r) (hr : r.isJump = true) : ∃ s, child r.address s ∈ callers c ∧ childStep x (child r.address s) = some (pc c x P m i r).first := by
  have h := Q.st.closed.2 _ (pc_mem hi) (by rw [pc_request]; exact hr)
  rw [pc_request] at h
  obtain ⟨b, hb, ⟨h1, h2, h3⟩, h4⟩ := P1596.mem_entered.1 h
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [h3] at hs
  subst hs
  exact ⟨s, hb, h4⟩

theorem inj_x {a b : S12.Address} {s q : ℕ} (h : child a s ∈ callers c) (h' : child b q ∈ callers c) (hab : a = b) (he : childStep x (child a s) = childStep x (child b q)) : child a s = child b q := by
  subst hab
  obtain ⟨d, hd⟩ := Q.st.caller h
  obtain ⟨d', hd'⟩ := Q.st.caller h'
  obtain ⟨l, e, g1, g2, g3⟩ := P1597.childStep_child hd
  obtain ⟨l', e', g1', g2', g3'⟩ := P1597.childStep_child hd'
  rw [g1, g1'] at he
  cases he
  cases g2.symm.trans g2'
  have occ : ∀ b ∈ callers c, Occurs (rq c) b := by
    intro b hb
    obtain ⟨t, ht⟩ := Q.st.closed.1 b hb
    exact ⟨_, ht, (by rintro ⟨_, _, h⟩; cases h), .refl⟩
  exact Q.adm.unique _ _ (occ _ h) (occ _ h') d d' hd hd' (by rw [g3, g3'])

end Pair
end
theorem jump_moves {r : MosaicRequest} (h : r.isJump = true) : P866.moves r = true := by cases r <;> first | rfl | cases h
theorem sweep_moves {r : MosaicRequest} (h : r.isSweep = true) : P866.moves r = true := by cases r <;> first | rfl | cases h
end CriticalFK.P2112
