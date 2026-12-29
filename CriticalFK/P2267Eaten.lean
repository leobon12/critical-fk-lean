import CriticalFK.P2267Names
import CriticalFK.P2129Cell
import CriticalFK.P2129Slots

/-! P2267: **every dart which is left at the beginning of a piece is used up by a piece** (`eaten`): take, among the pieces which still have the dart at their beginning, the one with the longest name and then
the last one. A used dart of a designated jump is used up by no sweep and no terminal (`jump_only`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2267
open I01 S03 P873 P872 P865 P1514 P2244 P2129
open P866 (moves)

variable {x x₀ : PalmSample} {P P₀ : ℝ} {q : MosaicRequests} {m m₀ : MosaicMarks}

theorem jump_cons {i : ℕ} {r : MosaicRequest} (h : r.isJump = true) {d} : d ∈ Cons x P q m i r ↔ ∃ e, (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
    d ∈ At x r.address (readMosaicPiece x P q m i r).first \ range e.child.dart := by
  cases r <;> first | rfl | cases h

theorem st_mono {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {a b : ℕ} (h : a ≤ b) {z} (ha : mosaicState x n a = some z) : St x n b ⊆ St x n a := by
  rintro d ⟨w, hw, hd⟩
  exact ⟨z, ha, (state_anti hc h ha hw).2 hd⟩

theorem st_zero {n : S12.Address} {c} (hc : mosaicCaller x n = some c) : St x n 0 = nameDarts x n := by
  rw [nameDarts_eq hc]
  ext d
  exact ⟨fun ⟨z, hz, h⟩ => by cases (P874.requestState_zero hc).symm.trans hz; exact h, fun h => ⟨_, P874.requestState_zero hc, h⟩⟩

theorem move_caller (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) : ∃ c, mosaicCaller x r.address = some c :=
  caller_of (A.valid i r hi) (moves_free hr).1

theorem first_state (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) : ∃ z, mosaicState x r.address (firstAt x P m q i) = some z := by
  rw [firstAt_eq hi]
  rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
  · have hv := (A.valid i r hi).2.1
    rw [h] at hv ⊢
    exact Option.isSome_iff_exists.1 hv
  · obtain ⟨z, e, h1, -⟩ := jump_before hi h (A.valid i r hi)
    exact ⟨z, h1⟩
  · have hv := (A.valid i r hi).2.1
    rw [h] at hv ⊢
    exact Option.isSome_iff_exists.1 hv

/-- What a piece uses up is there at its beginning. -/
theorem cons_first (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) : Cons x P q m i r ⊆ St x r.address (firstAt x P m q i) := by
  obtain ⟨c, hc⟩ := move_caller A hi hr
  obtain ⟨z, hz⟩ := first_state A hi hr
  intro d hd
  rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
  · rw [h] at hd
    obtain ⟨l, h1, h2, h3⟩ := hd
    rw [← h, ← firstAt_eq hi] at h1
    exact st_mono hc h1 hz (at_sub _ h3)
  · obtain ⟨e, h1, h2, -⟩ := (jump_cons h).1 hd
    rw [firstAt_eq hi]; exact at_sub _ h2
  · rw [h] at hd
    rw [firstAt_eq hi, h]; exact hd

/-- What is left after a piece, or used up by it, or, at a jump, cut off. -/
theorem split_piece (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) (ht : ∀ t, r ≠ .terminal r.address t) {d}
    (hd : d ∈ St x r.address (firstAt x P m q i)) : d ∈ Cons x P q m i r ∨ d ∈ St x r.address (lastAt x P m q i) ∨
      (r.isJump = true ∧ ∃ e, (mosaicTrace x r.address)[firstAt x P m q i]? = some e ∧ d ∈ range e.child.dart) := by
  obtain ⟨c, hc⟩ := move_caller A hi hr
  rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
  · by_cases h1 : d ∈ St x r.address (lastAt x P m q i)
    · exact .inr (.inl h1)
    left
    have hv := A.valid i r hi
    have hg := (grow A hi hr ht).le
    obtain ⟨w, hw⟩ : ∃ w, mosaicState x r.address (lastAt x P m q i) = some w := by
      rw [lastAt_eq hi]
      have h2 := hv.2.2.1
      rw [h] at h2 ⊢
      exact Option.isSome_iff_exists.1 h2
    have h3 := (between_iff hc hg (P1374.state_length (by rw [hw]; rfl))).2 ⟨hd, h1⟩
    rw [firstAt_eq hi, lastAt_eq hi] at h3
    rw [h] at h3 ⊢
    exact h3
  · obtain ⟨z, e, h1, h2, -⟩ := jump_before hi h (A.valid i r hi)
    rw [jump_last A hi h]
    rw [← firstAt_eq hi] at h1 h2
    obtain ⟨-, -, -, -, -, h3⟩ := step_data hc h2
    by_cases h4 : d ∈ range e.after.disk.dart
    · exact .inr (.inl ⟨_, h3, h4⟩)
    by_cases h5 : d ∈ range e.child.dart
    · exact .inr (.inr ⟨h, e, h2, h5⟩)
    · refine .inl ((jump_cons h).2 ⟨e, by rw [← firstAt_eq hi]; exact h2, ?_, h5⟩)
      rw [← firstAt_eq hi]
      exact (at_iff h2).2 ⟨hd, h4⟩
  · exact absurd h (ht t)

/-- **Every dart is used up.** The dart t0 which is not there at the beginning is not there at the end. -/
theorem eaten (G : Good x₀ P₀ q m₀) (F : Full x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {d t0} {i₀ : ℕ} {r₀ : MosaicRequest} (hi₀ : q[i₀]? = some r₀) (hr₀ : moves r₀ = true)
    (h1 : d ∈ St x r₀.address (firstAt x P m q i₀)) (h2 : t0 ∉ St x r₀.address (firstAt x P m q i₀)) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ moves r = true ∧ d ∈ Cons x P q m i r ∧ t0 ∉ St x r.address (firstAt x P m q i) := by
  let T : Finset ℕ := (Finset.range q.length).filter fun i => ∃ r, q[i]? = some r ∧ moves r = true ∧ d ∈ St x r.address (firstAt x P m q i) ∧ t0 ∉ St x r.address (firstAt x P m q i)
  have mem : ∀ {i r}, q[i]? = some r → moves r = true → d ∈ St x r.address (firstAt x P m q i) → t0 ∉ St x r.address (firstAt x P m q i) → i ∈ T := fun h1 h2 h3 h4 =>
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 h1).1, _, h1, h2, h3, h4⟩
  let f : ℕ → ℕ ×ₗ ℕ := fun i => toLex (((q[i]?).map fun r => r.address.length).getD 0, firstAt x P m q i)
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image f ⟨i₀, mem hi₀ hr₀ h1 h2⟩
  obtain ⟨-, r, k1, k2, k3, k4⟩ := Finset.mem_filter.1 hi
  have fi : ∀ {j s}, q[j]? = some s → f j = toLex (s.address.length, firstAt x P m q j) := fun h => by simp only [f, h, Option.map_some, Option.getD_some]
  refine ⟨i, r, k1, k2, ?_, k4⟩
  by_cases ht : ∃ t, r = .terminal r.address t
  · obtain ⟨t, h⟩ := ht
    rw [firstAt_eq k1] at k3
    rw [h] at k3 ⊢; exact k3
  have ht : ∀ t, r ≠ .terminal r.address t := fun t h => ht ⟨t, h⟩
  obtain ⟨c, hc⟩ := move_caller A.toFine k1 k2
  obtain ⟨z, hz⟩ := first_state A.toFine k1 k2
  have hg := grow A.toFine k1 k2 ht
  rcases split_piece A.toFine k1 k2 ht k3 with h | h | ⟨hj, e, he, h⟩
  · exact h
  · exfalso
    obtain ⟨i', r', a1, a2, a3, a4⟩ := G.next_piece k1 k2 ht
    have e := a4 x P m A hm
    have h3 := hmax i' (mem a1 a2 (by rw [a3, e]; exact h) (by rw [a3, e]; exact fun h => k4 (st_mono hc hg.le hz h)))
    rw [fi a1, fi k1, Prod.Lex.toLex_le_toLex] at h3
    rw [a3] at h3
    rcases h3 with h3 | ⟨-, h3⟩
    · exact lt_irrefl _ h3
    · dsimp only at h3; omega
  · exfalso
    obtain ⟨s, b1, b2⟩ := child_name G F A hm k1 hj
    obtain ⟨d', hd'⟩ := caller_occurs A.toFine b1
    obtain ⟨e', -, -, he', -, c1, -⟩ := birth_data hd'
    rw [b2, he] at he'
    cases he'
    obtain ⟨i', r', a1, a2, a3, a4⟩ := zero_named G F (named_of_occurs b1)
    have hst : St x r'.address (firstAt x P m q i') = range e.child.dart := by rw [a4, a3, st_zero hd', c1]
    have h3 := hmax i' (mem a1 a2 (by rw [hst]; exact h) (by rw [hst]; exact fun h => k4 (at_sub _ (child_at hc he h))))
    rw [fi a1, fi k1, Prod.Lex.toLex_le_toLex, a3, child_length] at h3
    rcases h3 with h3 | ⟨h3, -⟩ <;> dsimp only at h3 <;> omega

theorem cons_name (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) : Cons x P q m i r ⊆ nameDarts x r.address := by
  obtain ⟨c, hc⟩ := move_caller A hi hr
  exact (cons_first A hi hr).trans (st_sub hc _)

/-- A piece which uses up a dart of a step uses up the whole step, if this is not its own jump. -/
theorem cons_step (A : Fine x P q m) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) {d} (hd : d ∈ Cons x P q m i r) {l : ℕ} (hl : d ∈ At x r.address l) :
    At x r.address l ⊆ Cons x P q m i r ∨ (r.isJump = true ∧ firstAt x P m q i = l) := by
  obtain ⟨c, hc⟩ := move_caller A hi hr
  have one : ∀ {l'}, d ∈ At x r.address l' → l' = l := fun h => by by_contra h'; exact disjoint_left.1 (at_disj hc h') h hl
  rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
  · left
    rw [h] at hd
    obtain ⟨l', h1, h2, h3⟩ := hd
    obtain rfl := one h3
    intro v hv
    rw [h]; exact ⟨l', h1, h2, hv⟩
  · obtain ⟨e, h1, h2, -⟩ := (jump_cons h).1 hd
    exact .inr ⟨h, by rw [firstAt_eq hi]; exact one h2⟩
  · left
    obtain ⟨z, hz⟩ := first_state A hi hr
    have h1 := st_at_le hc hl (cons_first A hi hr hd)
    intro v hv
    have := st_mono hc h1 hz (at_sub _ hv)
    rw [firstAt_eq hi] at this
    rw [h] at this ⊢; exact this

/-- **A dart which a designated jump uses up is used up by no other step.** -/
theorem jump_only (A : Adm x P q m) {i i' : ℕ} {r r' : MosaicRequest} (hi : q[i]? = some r) (hj : r.isJump = true) (hi' : q[i']? = some r') (hr' : moves r' = true) {d}
    (hd : d ∈ Cons x P q m i r) (hd' : d ∈ Cons x P q m i' r') : Cons x P q m i r ⊆ Cons x P q m i' r' := by
  have hr := jump_moves hj
  have A₀ := A.toFine
  obtain ⟨c, hc⟩ := move_caller A₀ hi hr
  obtain ⟨c', hc'⟩ := move_caller A₀ hi' hr'
  have n1 := cons_name A₀ hi hr
  have n2 := cons_name A₀ hi' hr'
  obtain ⟨e, he, h1, h2⟩ := (jump_cons hj).1 hd
  have same : r.address = r'.address → Cons x P q m i r ⊆ Cons x P q m i' r' := fun hn => by
    by_cases hii : i = i'
    · subst hii; obtain rfl := Option.some.inj (hi.symm.trans hi'); exact subset_rfl
    rcases cons_step A₀ hi' hr' hd' (hn ▸ h1) with h | ⟨h, hf⟩
    · intro v hv
      obtain ⟨e', -, h3, -⟩ := (jump_cons hj).1 hv
      exact h (hn ▸ h3)
    · intro v hv
      obtain ⟨e', h3, h4, h5⟩ := (jump_cons hj).1 hv
      rw [firstAt_eq hi'] at hf
      refine (jump_cons h).2 ⟨e', ?_, ?_, h5⟩
      · rw [hf, ← hn]; exact h3
      · rw [hf, ← hn]; exact h4
  rcases P865.nest A.unique (occurs_of hi (moves_free hr).1) (occurs_of hi' (moves_free hr').1) hc hc' with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact same h
    · exfalso
      obtain ⟨b, hb, h3⟩ := under_some hw hc'
      obtain ⟨l, e', he', -, h4, h5⟩ := child_darts hb
      have h6 : d ∈ range e'.child.dart := h4 ▸ h3 (n2 hd')
      obtain rfl : l = _ := by by_contra h'; exact disjoint_left.1 (at_disj hc h') (h5 h6) h1
      cases he.symm.trans he'
      exact h2 h6
  · rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact same h.symm
    · obtain ⟨b, hb, h3⟩ := under_some hw hc
      obtain ⟨l, e', he', -, h4, h5⟩ := child_darts hb
      have h6 : d ∈ range e'.child.dart := h4 ▸ h3 (n1 hd)
      rcases cons_step A₀ hi' hr' hd' (h5 h6) with h | ⟨h, hf⟩
      · exact fun v hv => h (h5 (h4 ▸ h3 (n1 hv)))
      · exfalso
        obtain ⟨e'', k1, -, k2⟩ := (jump_cons h).1 hd'
        rw [← firstAt_eq hi', hf] at k1
        cases he'.symm.trans k1
        exact k2 h6
  · exact absurd (n2 hd') (disjoint_left.1 h (n1 hd))
end CriticalFK.P2267
