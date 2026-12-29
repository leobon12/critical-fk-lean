import CriticalFK.P2155Pair

/-! P2155: the pieces of y are laid out as in `Lay`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2155
open I01 S03 P873 P872 P865 P2119 P564
open P1302 (callers childStep entered stopStep)
open P1598 (rq pc pc_request pc_mem mem_pc)
open P1983 (address_mem)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {N : ℕ} {x y : PalmSample}

theorem sep_congr {x y : PalmSample} {p q : MosaicPiece x} {p' q' : MosaicPiece y} (r1 : p'.request = p.request) (r2 : q'.request = q.request)
    (f1 : p'.first = p.first) (f2 : q'.first = q.first) (l1 : p'.last = p.last) (l2 : q'.last = q.last)
    (a1 : p'.outerStart = p.outerStart) (a2 : q'.outerStart = q.outerStart) (b1 : p'.outerStop = p.outerStop) (b2 : q'.outerStop = q.outerStop)
    (h : p.Separate q) : p'.Separate q' := by
  unfold MosaicPiece.Separate at h ⊢
  rw [r1, r2, f1, f2, l1, l2, a1, a2, b1, b2]
  exact h

/-- Two jump requests at one step of x are two slices of one ring. -/
theorem once_x (A : Adm x P (rq c) m) {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j)
    (hr : r.isJump = true) (hs : s.isJump = true) (ha : r.address = s.address) (hf : (pc c x P m i r).first = (pc c x P m j s).first) :
    isRing r = true ∧ isRing s = true := by
  have jx : ∀ {i r}, (rq c)[i]? = some r → r.isJump = true → designatedStep x P (rq c) m r.address i = some (pc c x P m i r).first :=
    fun hi hr => (P1514.jump_first hr hi (A.valid _ _ hi)).1
  obtain ⟨e, h1, -, h2, h3, h4, -, h5⟩ := P1983.jump_of hi hr (jx hi hr)
  obtain ⟨e', h1', -, h2', h3', h4', -, h5'⟩ := P1983.jump_of hj hs (jx hj hs)
  rw [← ha, ← hf] at h1' h4'
  cases h1.symm.trans h1'
  rcases h5 with ⟨⟨sd, k, hst⟩, hR⟩ | ⟨sd, runs, hst, hR, -⟩ <;> rcases h5' with ⟨⟨sd', k', hst'⟩, hR'⟩ | ⟨sd', runs', hst', hR', -⟩
  · exfalso
    obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> first | exact ⟨_, _, rfl⟩ | (cases hr; done) | simp [isRing] at hR
    obtain ⟨a', ε', rfl⟩ : ∃ a ε, s = .bridge a ε := by cases s <;> first | exact ⟨_, _, rfl⟩ | (cases hs; done) | simp [isRing] at hR'
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (A.valid i _ hi).2.1
    have e1 := P1983.owned_bridge hz h3
    have e2 := P1983.owned_bridge (h4'.trans (h4.symm.trans hz)) h3'
    obtain ⟨d, hd, -⟩ := P1597.bridge_foot A hi
    exact disjoint_left.1 (A.apart i _ j _ hi hj hij).1 hd (e2.symm ▸ e1 ▸ hd)
  · rw [hst] at hst'; cases hst'
  · rw [hst] at hst'; cases hst'
  · exact ⟨hR, hR'⟩

namespace Two
variable (T : Two c P m N x y)
include T

theorem sep_y {i r j s} (hi : (rq c)[i]? = some r) (hj : (rq c)[j]? = some s) (hij : i ≠ j) :
    (pc c y P m i r).Separate (pc c y P m j s) :=
  sep_congr ((pc_request i r).trans (pc_request i r).symm) ((pc_request j s).trans (pc_request j s).symm) (T.first hi) (T.first hj)
    (T.last hi) (T.last hj) (T.outer0 hi) (T.outer0 hj) (T.outer1 hi) (T.outer1 hj) (T.x_term.adm.separate i r j s hi hj hij)

theorem valid_time {r : MosaicRequest} {t : MosaicTime} (h : ValidTime x P (rq c) m r.address t) :
    ValidTime y P (rq c) m r.address t := by
  refine ⟨h.1, h.2.1, fun j hj => ?_⟩
  have h1 := h.2.2 j hj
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
  have := T.jump_y hs hk
  rw [ha] at this
  rw [this]; rfl

theorem valid_y {i r} (hi : (rq c)[i]? = some r) : (pc c y P m i r).Valid P (rq c) m := by
  have hv := T.x_term.adm.valid i r hi
  have hm := List.mem_of_getElem? hi
  have ha := address_mem hi
  obtain ⟨d, hd⟩ := T.caller_y ha
  have h0 := T.state_y ha (Nat.zero_le _)
  have hP0 : 0 < P := hv.1
  have hla := last_le (x := x) (P := P) (m := m) hi
  have e1 := T.first hi
  have e2 := T.last hi
  have e3 := T.outer0 hi
  have e4 := T.outer1 hi
  -- a jump
  have jmp : r.isJump = true → ∃ e e', (pc c y P m i r).events = [e'] ∧ (pc c y P m i r).before.isSome ∧ (pc c y P m i r).after.isSome ∧
      (mosaicTrace x r.address)[(pc c x P m i r).first]? = some e ∧ e'.step = e.step := by
    intro hr
    obtain ⟨e', h1, -, -, he, hb, haf, -⟩ := P1983.jump_of hi hr (T.jump_y hi hr)
    have h2 : (pc c x P m i r).last = (pc c x P m i r).first + 1 := (P1514.jump_first hr hi hv).2
    obtain ⟨e, e'', k1, k2, k3⟩ := T.events ha (show (pc c x P m i r).first < _ by omega)
    cases h1.symm.trans k2
    refine ⟨e, e', he, ?_, by erw [haf]; rfl, k1, k3⟩
    erw [hb]; exact T.state_y ha (by omega)
  cases r with
  | fresh a =>
    obtain ⟨-, -, -, d', hd', hf, -, -, h4⟩ := hv
    obtain ⟨φ, hφ⟩ := T.pair.kin.perm
    exact ⟨hP0, h0, h0, d, hd, (T.pair.kin.img hφ ha hd' hd).fresh.trans hf, (T.seeds _).1, (T.seeds _).2, h4⟩
  | sweep a t u =>
    obtain ⟨-, -, -, h1, h2, h3, -⟩ := hv
    have h3 : (pc c x P m i (.sweep a t u)).first < (pc c x P m i (.sweep a t u)).last := h3
    have hla : (pc c x P m i (.sweep a t u)).last ≤ stopStep c x P m a := hla
    have b1 : (mosaicState y a (pc c y P m i (.sweep a t u)).first).isSome = true := T.state_y ha (by omega)
    have b2 : (mosaicState y a (pc c y P m i (.sweep a t u)).last).isSome = true := T.state_y ha (by omega)
    refine ⟨hP0, b1, b2, T.valid_time (r := .sweep a t u) h1, T.valid_time (r := .sweep a t u) h2,
      (show (pc c y P m i (.sweep a t u)).first < (pc c y P m i (.sweep a t u)).last by omega), ?_⟩
    have hl : stopStep c x P m a ≤ (mosaicTrace y a).length := T.stop_le ha
    change (((mosaicTrace y a).drop (pc c y P m i (.sweep a t u)).first).take
      ((pc c y P m i (.sweep a t u)).last - (pc c y P m i (.sweep a t u)).first)).length = _
    rw [List.length_take, List.length_drop]
    exact min_eq_left (by omega)
  | terminal a t =>
    obtain ⟨-, -, -, h1, h2⟩ := hv
    have hla : (pc c x P m i (.terminal a t)).first ≤ stopStep c x P m a := hla
    have b1 : (mosaicState y a (pc c y P m i (.terminal a t)).first).isSome = true := T.state_y (a := a) ha (e1.le.trans hla)
    exact ⟨hP0, b1, b1, T.valid_time (r := .terminal a t) h1, fun h => lt_of_lt_of_eq (h2 h) e1.symm⟩
  | central t u =>
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hv
    exact ⟨hP0, h0, h0, h1, h2, h3, h4, h5, h6, lt_of_eq_of_lt e3 (lt_of_lt_of_eq h7 e4.symm), e4.le.trans (h8.trans_eq T.pair.kin.blue.symm)⟩
  | bridge a ε =>
    obtain ⟨e, e', g1, g2, g3, -⟩ := jmp rfl
    unfold MosaicPiece.Valid at hv ⊢
    rw [pc_request] at *
    exact ⟨hP0, g2, g3, hv.2.2.2.1, by rw [g1]; rfl⟩
  | face a ε =>
    obtain ⟨e, e', g1, g2, g3, -⟩ := jmp rfl
    unfold MosaicPiece.Valid at hv ⊢
    rw [pc_request] at *
    exact ⟨hP0, g2, g3, hv.2.2.2.1, by rw [g1]; rfl⟩
  | chunk a ε t u =>
    obtain ⟨e, e', g1, g2, g3, g4, g5⟩ := jmp rfl
    obtain ⟨-, e1', -, s, runs, -, he1, -, -, -, hs, o1, o2, -⟩ := ring_read (r := .chunk a ε t u) rfl hv
    cases g4.symm.trans he1
    unfold MosaicPiece.Valid at hv ⊢
    rw [pc_request] at *
    obtain ⟨-, -, -, h1, h2, h3, h4, h5, h6, h7, -⟩ := hv
    exact ⟨hP0, g2, g3, h1, h2, h3, h4, h5, h6, h7, lt_of_eq_of_lt e3 (lt_of_lt_of_eq o1 e4.symm), by rw [g1]; rfl,
      e', by rw [g1]; exact List.mem_singleton_self _, s, runs, g5.trans hs, e4.le.trans o2⟩

theorem nil_mem : [] ∈ callers c := by
  obtain ⟨d, hd⟩ := T.x_term.caller T.shut.2.2
  obtain ⟨pair, hp⟩ := cut_of hd
  obtain ⟨k, -⟩ := (central_panel hp).2.2.1 0 T.pair.kin.bx
  obtain ⟨j, hj, -⟩ := central_full T.x_term.adm hp k
  obtain ⟨t, u, hj⟩ := mem_centrals.1 hj
  exact address_mem hj

theorem kid_y {a s} (h : child a s ∈ callers c) : ∃ l, childStep y (child a s) = some l ∧ childStep x (child a s) = some l ∧ l ∈ entered c x a := by
  have hn := P1596.child_ne a s
  obtain ⟨d, hd⟩ := T.x_term.caller h
  obtain ⟨l, e, h1, h2, -⟩ := P1597.childStep_child hd
  exact ⟨l, (T.pair.kin.born _ h hn.1 hn.2).trans h1, h1, P1596.mem_entered.2 ⟨_, h, ⟨hn.1, hn.2, P1596.child_drop a s⟩, h1⟩⟩

/-- **The pieces of y are laid out without overlaps, and only disks without a triangle are left out.** -/
theorem lay : Lay c P m y where
  valid := fun i r hi => T.valid_y hi
  sep := fun i r j s hi hj hij => T.sep_y hi hj hij
  live := fun a ha => T.live ha
  blue := T.pair.kin.blue ▸ T.pair.kin.bx
  nil := T.nil_mem
  red := T.shut.2.2
  term := fun a ha => T.x_term.term ha
  kid := fun a s h => by
    obtain ⟨l, h1, -, h2⟩ := T.kid_y h
    refine ⟨l, h1, fun i t hi => ?_, fun i t u hi h3 => ?_⟩
    · rw [T.first hi]; exact T.x_term.terminal_free h2 hi
    · rw [T.first hi] at h3
      rw [T.last hi]; exact T.x_term.sweep_free h2 hi h3
  inj := fun a s s' h h' he => by
    have hn := P1596.child_ne a s
    have hn' := P1596.child_ne a s'
    exact child_inj (T.pair.kin.right.inj _ h _ h' hn.1 hn.2 hn'.1 hn'.2 (by rw [P1596.child_drop, P1596.child_drop]) he)
  once := fun i r j s hi hj hij hr hs ha hf => by
    rw [T.first hi, T.first hj] at hf
    exact once_x T.x_term.adm hi hj hij hr hs ha hf
  rest := fun a i t hi l hl => by
    have ha : a ∈ callers c := address_mem hi
    rw [← T.stop_eq hi] at hl
    by_cases hs : ∃ j r, (rq c)[j]? = some r ∧ r.address = a ∧ r.isSweep = true ∧ (pc c x P m j r).first ≤ l ∧ l < (pc c x P m j r).last
    · left
      obtain ⟨j, r, hj, hr, h1, h2, h3⟩ := hs
      obtain ⟨u, v, rfl⟩ : ∃ u v, r = .sweep a u v := by
        subst hr; cases r <;> first | exact ⟨_, _, rfl⟩ | cases h1
      exact ⟨j, u, v, hj, by rw [T.first hj]; exact h2, by rw [T.last hj]; exact h3⟩
    right
    have hs' : ∀ i r, (rq c)[i]? = some r → r.address = a → r.isSweep = true → ¬ ((pc c x P m i r).first ≤ l ∧ l < (pc c x P m i r).last) :=
      fun j r hj hr h1 h2 => hs ⟨j, r, hj, hr, h1, h2⟩
    intro e' he'
    obtain ⟨e, e'', k1, k2, k3⟩ := T.events ha hl
    cases he'.symm.trans k2
    refine ⟨?_, fun s runs hst o ho => ?_⟩
    · by_cases hn : l ∈ entered c x a
      · left
        obtain ⟨b, hb, ⟨h1, h2, h3⟩, h4⟩ := P1596.mem_entered.1 hn
        obtain ⟨s, hsb⟩ := P1596.child_of h1 h2
        rw [h3] at hsb
        subst hsb
        exact ⟨s, hb, (T.pair.kin.born _ hb h1 h2).trans h4⟩
      · right
        rintro t ⟨d, hd⟩
        have hE := T.x_term.empty_child ha hl hs' hn k1
        have hF := T.same_fill ha hl hs' hn k1 k2
        obtain ⟨dx, hdx⟩ := T.x_term.caller ha
        obtain ⟨dy, hdy⟩ := T.caller_y ha
        obtain ⟨zx, -, px, wx, -, -⟩ := step_data hdx k1
        obtain ⟨zy, -, py, wy, -, -⟩ := step_data hdy k2
        have hc : diskCrossed e'.child.filling.2 d := ((exact_event wy py).1.2.1 d).2 ⟨t, hd⟩
        have key : ∀ F : S08.Filling, F = e.child.filling → ∀ d : DiskDart F.2, ¬ diskCrossed F.2 d := by
          rintro _ rfl d hc
          obtain ⟨t, ht⟩ := ((exact_event wx px).1.2.1 d).1 hc
          exact hE t ⟨d, ht⟩
        exact key _ hF d hc
    · obtain ⟨j, r', hj, h1, h2, h3, h4, h5⟩ := T.x_term.ring_full ha hl hs' k1 (k3.symm.trans hst) ho
      exact ⟨j, r', hj, h1, h2, by rw [T.first hj]; exact h3, by rw [T.outer0 hj]; exact h4, by rw [T.outer1 hj]; exact h5⟩
  central := fun o ho => by
    obtain ⟨d, hd⟩ := T.x_term.caller T.shut.2.2
    obtain ⟨pair, hp⟩ := cut_of hd
    obtain ⟨k, rfl⟩ := (central_panel hp).2.2.1 o (ho.trans_eq T.pair.kin.blue)
    obtain ⟨j, hj, h⟩ := central_full T.x_term.adm hp k
    obtain ⟨t, u, hj⟩ := mem_centrals.1 hj
    rw [span_eq hj, Finset.mem_Ico] at h
    exact ⟨j, t, u, hj, by rw [T.outer0 hj]; exact h.1, by rw [T.outer1 hj]; exact h.2⟩

end Two
end CriticalFK.P2155
