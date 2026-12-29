import CriticalFK.P1923Plan
import CriticalFK.P1597Main

/-! P1958: `P1923.Gap4`. In a whole chart every child leaves its parent at a designated jump: the steps before the
terminal of the parent are covered by its sweeps and jumps (`NoGap`), and the darts of the terminal of the child, which exists by
`Closed`, lie neither in a sweep nor in the terminal of the parent. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1958
open I01 S03 P873 P872 P865

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- The steps before a piece are covered by the sweeps and the jumps of the same caller. -/
theorem covered (hx : c.Realized x P m) (hN : P1300.NoGap (finiteMosaicPieces x P c.key.requests m)) {l : ℕ} :
    ∀ (n i : ℕ) (r : MosaicRequest), (P1752.reqs c)[i]? = some r → (P1752.pieceOf c x P m i r).first = n → l < n →
      ∃ j s, (P1752.reqs c)[j]? = some s ∧ s.address = r.address ∧ (s.isSweep = true ∨ s.isJump = true) ∧
        (P1752.pieceOf c x P m j s).first ≤ l ∧ l < (P1752.pieceOf c x P m j s).last := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hn hl
    obtain ⟨q, hq, ha, hk, he⟩ := hN _ (P1597.piece_mem (x := x) (P := P) (m := m) hi) (by
      change 0 < (P1752.pieceOf c x P m i r).first; omega)
    obtain ⟨j, hj, hqe⟩ := P1302.piece_read hq
    generalize q.request = s at hj hqe ha hk
    subst hqe
    rw [request_eq] at ha
    change (P1752.pieceOf c x P m j s).last = (P1752.pieceOf c x P m i r).first at he
    by_cases h : (P1752.pieceOf c x P m j s).first ≤ l
    · exact ⟨j, s, hj, ha, hk, h, by omega⟩
    · have hlt : (P1752.pieceOf c x P m j s).first < n := by
        rcases hk with hs | hs
        · have := (P1752.durOf_eq hx hj hs).1; omega
        · obtain ⟨_, -, h1, -⟩ := P1302.jump_facts hx.1 (P1752.piece_valid hx hj).2
            (by rw [P562.readMosaicPiece_request]; exact hs)
          omega
      obtain ⟨j', s', h1, h2, h3⟩ := ih _ hlt j s hj rfl (not_le.mp h)
      exact ⟨j', s', h1, h2.trans ha, h3⟩

/-- **The step of the birth is designated.** -/
theorem birth (hx : c.Realized x P m) (hN : P1300.NoGap (finiteMosaicPieces x P c.key.requests m)) {n : S12.Address} {s i i' : ℕ}
    {t t' : MosaicTime} (hi : (P1752.reqs c)[i]? = some (.terminal (child n s) t))
    (hi' : (P1752.reqs c)[i']? = some (.terminal n t')) :
    ∃ j r, (P1752.reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = n ∧
      P1302.childStep x (child n s) = some (P1752.pieceOf c x P m j r).first := by
  have A : Adm x P (P1752.reqs c) m := adm_of hx.1
  obtain ⟨d, hd, ⟨y, hy⟩, hsub⟩ := A.darts hi
  obtain ⟨cn, hc, -⟩ := A.darts hi'
  obtain ⟨l, e, hstep, he, hde⟩ := P1597.childStep_child hd
  have hye : y ∈ range e.child.dart := by
    have := hsub hy; rwa [nameDarts_eq hd, hde] at this
  have hyl : y ∈ At x n l := child_at hc he hye
  have hne : i ≠ i' := by
    rintro rfl
    have := Option.some.inj (hi.symm.trans hi')
    injection this with h; exact P865.child_ne _ _ h
  have hlt : l < (P1752.pieceOf c x P m i' (.terminal n t')).first := by
    by_contra h
    obtain ⟨z', hz', -⟩ := A.alive i' n t' hi'
    have hz2 : mosaicState x n (P1752.pieceOf c x P m i' (.terminal n t')).first = some z' := hz'
    obtain ⟨z, _, hz, -, hyz, -⟩ := hyl
    refine Set.disjoint_left.mp (A.apart i _ i' _ hi hi' hne).1 hy ?_
    unfold MosaicPiece.ownedDarts
    rw [request_eq]
    simp only [hz']
    exact (state_anti hc (not_lt.mp h) hz2 hz).2 hyz
  obtain ⟨j, r, hj, ha, hk, h1, h2⟩ := covered hx hN _ i' _ hi' rfl hlt
  have ha' : r.address = n := ha
  rcases hk with hk | hk
  · exfalso
    cases r with
    | sweep a u v =>
      obtain rfl : a = n := ha'
      refine Set.disjoint_left.mp (A.apart i _ j _ hi hj (by
        rintro rfl; have := Option.some.inj (hi.symm.trans hj); cases this)).1 hy ?_
      unfold MosaicPiece.ownedDarts
      rw [request_eq]
      refine ⟨e, ?_, hye⟩
      refine List.mem_of_getElem? (i := l - (P1752.pieceOf c x P m j (.sweep a u v)).first) ?_
      change (((mosaicTrace x a).drop (P1752.pieceOf c x P m j (.sweep a u v)).first).take
        ((P1752.pieceOf c x P m j (.sweep a u v)).last - (P1752.pieceOf c x P m j (.sweep a u v)).first))[_]? = _
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
      exact he
    | _ => cases hk
  · obtain ⟨_, -, h3, -⟩ := P1302.jump_facts hx.1 (P1752.piece_valid hx hj).2
      (by rw [P562.readMosaicPiece_request]; exact hk)
    refine ⟨j, r, hj, hk, ha', ?_⟩
    rw [hstep]
    congr 1
    change (P1752.pieceOf c x P m j r).last = (P1752.pieceOf c x P m j r).first + 1 at h3
    omega

/-- `P1923.Gap4`. -/
theorem Gap4_of : CriticalFK.P1923.Gap4 := by
  intro c _ P _ m x hW
  obtain ⟨hx, hB, hC, -, -⟩ := hW
  have key : ∀ b : S12.Address, ∃ j, b ∈ P1302.callers c → b ≠ [] → b ≠ [0] → ∃ r, (P1752.reqs c)[j]? = some r ∧
      r.isJump = true ∧ r.address = b.dropLast ∧ P1302.childStep x b = some (P1752.pieceOf c x P m j r).first := by
    intro b
    by_cases h : b ∈ P1302.callers c ∧ b ≠ [] ∧ b ≠ [0]
    · obtain ⟨hb, h1, h2⟩ := h
      obtain ⟨t, ht⟩ := hC.1 b hb
      obtain ⟨t', ht'⟩ := hC.1 _ (P1596.drop_mem hb h1 h2)
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp ht
      obtain ⟨i', hi'⟩ := List.mem_iff_getElem?.mp ht'
      obtain ⟨s, hs⟩ := P1596.child_of h1 h2
      rw [hs] at hi
      obtain ⟨j, r, h3, h4, h5, h6⟩ := birth hx hB.2.2.1 hi hi'
      exact ⟨j, fun _ _ _ => ⟨r, h3, h4, h5, by rw [← hs] at h6; exact h6⟩⟩
    · exact ⟨0, fun h0 h1 h2 => absurd ⟨h0, h1, h2⟩ h⟩
  choose J hJ using key
  exact ⟨J, hJ⟩

end CriticalFK.P1958

#print axioms CriticalFK.P1958.Gap4_of
