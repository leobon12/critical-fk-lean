import CriticalFK.P2246Near

/-! P2276: one step of an exploration on the cyclic list of its rim. A step takes out a block B next to the active slot and puts new labels X in its place (`frame_splice`). So two OLD labels which
become neighbours at the step meet in an end of the active edge (`turn_after`, `turn_child`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2276
open I01 S03 S08 P2052

/-! ### Cyclic lists -/
theorem cyc_rot {l l' : List ℕ} (h : l ~r l') {v w} (H : Cyc l v w) : Cyc l' v w := by
  obtain ⟨m, hm⟩ := h.symm
  rw [← hm] at H; exact cyc_rotate H

theorem get_left {Y B : List ℕ} {i v : ℕ} (h : Y[i]? = some v) : (Y ++ B)[i]? = some v := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h

/-- Two labels which follow each other after the block B was replaced by X and do not lie in X followed each other before, or the second one followed the last entry of B. -/
theorem splice {Y B X : List ℕ} {q v w : ℕ} (hB : B.getLast? = some q) (hv : v ∉ X) (hw : w ∉ X) (h : Cyc (Y ++ X) v w) : Cyc (Y ++ B) v w ∨ Cyc (Y ++ B) q w := by
  obtain ⟨i, h1, h2⟩ := h
  have hi : i < Y.length := by
    by_contra hi
    rw [List.getElem?_append_right (by omega)] at h1
    exact hv (List.mem_of_getElem? h1)
  rw [List.getElem?_append_left hi] at h1
  have hBl : 0 < B.length := by rcases B with _ | ⟨b, B⟩ <;> simp at hB ⊢
  have hy0 : 0 < Y.length := by omega
  by_cases hi' : i + 1 < Y.length
  · rw [Nat.mod_eq_of_lt (by rw [List.length_append]; omega), List.getElem?_append_left hi'] at h2
    exact .inl (cyc_step (get_left h1) (get_left h2))
  · have hX : X = [] := by
      by_contra hX
      have hXl : 0 < X.length := List.length_pos_iff.2 hX
      rw [Nat.mod_eq_of_lt (by rw [List.length_append]; omega), List.getElem?_append_right (by omega)] at h2
      exact hw (List.mem_of_getElem? h2)
    subst hX
    rw [List.append_nil, show i + 1 = Y.length by omega, Nat.mod_self] at h2
    refine .inr ⟨Y.length + (B.length - 1), ?_, ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, ← List.getLast?_eq_getElem?]; exact hB
    · rw [show Y.length + (B.length - 1) + 1 = (Y ++ B).length by rw [List.length_append]; omega, Nat.mod_self]; exact get_left h2

/-- Neighbours in a block C which stands after p. -/
theorem inside {Y C : List ℕ} {p q v w : ℕ} (h : Cyc C v w) : Cyc (Y ++ (p :: C ++ [q])) v w ∨ Cyc (Y ++ (p :: C ++ [q])) p w := by
  obtain ⟨i, h1, h2⟩ := h
  have key : ∀ {j u}, C[j]? = some u → (Y ++ (p :: C ++ [q]))[Y.length + 1 + j]? = some u := fun {j u} hj => by
    rw [List.getElem?_append_right (by omega), show Y.length + 1 + j - Y.length = j + 1 by omega, List.cons_append, List.getElem?_cons_succ]
    exact get_left hj
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  by_cases hi' : i + 1 < C.length
  · rw [Nat.mod_eq_of_lt hi'] at h2
    exact .inl (cyc_step (key h1) (key h2))
  · rw [show i + 1 = C.length by omega, Nat.mod_self] at h2
    refine .inr (cyc_step (i := Y.length) ?_ (key h2))
    rw [List.getElem?_append_right le_rfl]; simp

/-- The two entries before the last j ones. -/
theorem cut_two {l : List ℕ} {j a d : ℕ} (h1 : j + 2 ≤ l.length) (h2 : l[l.length - j - 1]? = some d) (h3 : l[l.length - j - 2]? = some a) :
    l = l.take (l.length - j - 2) ++ [a, d] ++ l.drop (l.length - j) := by
  have e1 := (List.take_append_drop (l.length - j - 2) l).symm
  obtain ⟨g3, g3'⟩ := List.getElem?_eq_some_iff.1 h3
  rw [show l.length - j - 1 = l.length - j - 2 + 1 by omega] at h2
  obtain ⟨g2, g2'⟩ := List.getElem?_eq_some_iff.1 h2
  rw [List.drop_eq_getElem_cons g3, List.drop_eq_getElem_cons g2, g3', g2', show l.length - j - 2 + 1 + 1 = l.length - j by omega] at e1
  conv_lhs => rw [e1]
  simp

/-! ### One step -/
section step
variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- q is the label of one of the two sides of the active edge. -/
def Edge {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) (q : ℕ) : Prop :=
  q = z.frame.active ∨ ∃ d, sideNumber (z.disk.dart d) = z.frame.active ∧ sideNumber (z.disk.dart (diskFlip z.disk.filling.2 d)) = q

theorem rim_rot {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (h : z.Valid) :
    z.disk.boundary ~r z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target] := by
  obtain ⟨-, -, i, hi⟩ := h
  exact ⟨i, by rw [← hi]; simp [SlotFrame.slots]⟩

theorem frame_splice (hv : IsPeelEvent x z e) : ∃ Y B X q, z.disk.boundary ~r Y ++ B ∧ e.after.disk.boundary ~r Y ++ X ∧ (∀ v ∈ X, v ∉ z.disk.boundary) ∧
    B.getLast? = some q ∧ Edge z q ∧ ((∃ s j, e.step = .bridge s j) → ∃ p C, Edge z p ∧ B = p :: C ++ [q] ∧ e.child.boundary = C) := by
  have r1 := rim_rot hv.1
  have r2 := rim_rot hv.2.1
  have hch : ∀ s j, e.step = .bridge s j → e.child.boundary = P799.bridgeList z.frame s j := fun s j hs => P799.bridgeBoundaries_of _ x z e hv s j hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  rcases e with ⟨st, ins, D, W⟩
  cases ins with
  | bridge s' j₁ p =>
    cases st with
    | face => exact h5.elim
    | bridge s j =>
      obtain ⟨rfl, rfl, -, -, hd⟩ := h5
      have hch := hch _ _ rfl
      change bridgeSlots _ _ _ _ = _ at h4
      rw [P160.bridge_eq] at h4
      split_ifs at h4 with h0 h1
      obtain ⟨d, h2, h4⟩ := Option.bind_eq_some_iff.1 h4
      obtain ⟨a, h3, h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4 with h6
      obtain ⟨rfl, -⟩ := h6
      have h4 := Option.some.inj h4
      dsimp only at h4 r2 hch ⊢
      rw [← h4] at r2
      -- the side of the bridge
      set l := z.frame.sideList s with hl
      have hL : l = l.take (l.length - j - 2) ++ [a, d] ++ l.drop (l.length - j) := cut_two h1 h2 h3
      have hE : Edge z d := .inr hd
      cases s with
      | left =>
        have hl' : z.frame.left = l := rfl
        rw [hl'] at r1
        rw [hL] at r1
        refine ⟨[a] ++ (l.take (l.length - j - 2)).reverse ++ [z.frame.target] ++ z.frame.right, z.frame.active :: (l.drop (l.length - j)).reverse ++ [d], [], d,
          r1.trans ?_, r2.trans ?_, by simp, List.getLast?_concat, hE, fun _ => ⟨_, _, .inl rfl, rfl, ?_⟩⟩
        · have := List.isRotated_append (l := z.frame.right ++ (z.frame.active :: (l.drop (l.length - j)).reverse ++ [d])) (l' := [a] ++ (l.take (l.length - j - 2)).reverse ++ [z.frame.target])
          simpa using this
        · have := List.isRotated_append (l := z.frame.right) (l' := [a] ++ (l.take (l.length - j - 2)).reverse ++ [z.frame.target])
          simpa [SlotFrame.replace] using this
        · rw [hch]; simp [P799.bridgeList, hl, SlotFrame.sideList]
      | right =>
        have hl' : z.frame.right = l := rfl
        rw [hl'] at r1
        rw [hL] at r1
        refine ⟨z.frame.left.reverse ++ [z.frame.target] ++ l.take (l.length - j - 2) ++ [a], d :: l.drop (l.length - j) ++ [z.frame.active], [], z.frame.active,
          r1.trans ?_, r2.trans ?_, by simp, List.getLast?_concat, .inl rfl, fun _ => ⟨_, _, hE, rfl, ?_⟩⟩
        · have := List.isRotated_append (l := l.take (l.length - j - 2) ++ [a] ++ (d :: l.drop (l.length - j) ++ [z.frame.active])) (l' := z.frame.left.reverse ++ [z.frame.target])
          simpa using this
        · have := List.isRotated_append (l := l.take (l.length - j - 2) ++ [a]) (l' := z.frame.left.reverse ++ [z.frame.target])
          simpa [SlotFrame.replace] using this
        · rw [hch]; simp [P799.bridgeList, hl, SlotFrame.sideList]
  | face s' m xs o =>
    cases st with
    | bridge => exact h5.elim
    | face s runs =>
      obtain ⟨rfl, -, -, hnew, -⟩ := h5
      change faceSlots _ _ _ _ _ = _ at h4
      rw [P160.face_eq] at h4
      dsimp only at h4 r2 ⊢
      split_ifs at h4 with h0 h1 h2 h3
      · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
        split_ifs at h4
        rw [← Option.some.inj h4] at r2
        set l := z.frame.sideList s with hl
        have hL : l = l.dropLast ++ [a] := by
          have hne : l ≠ [] := by rintro h; rw [h] at ha'; simp at ha'
          rw [List.getLast?_eq_some_getLast hne] at ha'
          rw [← Option.some.inj ha', List.dropLast_append_getLast hne]
        cases s with
        | left =>
          have hl' : z.frame.left = l := rfl
          rw [hl', hL] at r1
          refine ⟨[a] ++ l.dropLast.reverse ++ [z.frame.target] ++ z.frame.right, [z.frame.active], [], z.frame.active, r1.trans ?_, r2.trans ?_, by simp, by simp, .inl rfl, by simp⟩
          · have := List.isRotated_append (l := z.frame.right ++ [z.frame.active]) (l' := [a] ++ l.dropLast.reverse ++ [z.frame.target])
            simpa using this
          · have := List.isRotated_append (l := z.frame.right) (l' := [a] ++ l.dropLast.reverse ++ [z.frame.target])
            simpa [SlotFrame.replace] using this
        | right =>
          have hl' : z.frame.right = l := rfl
          rw [hl', hL] at r1
          refine ⟨z.frame.left.reverse ++ [z.frame.target] ++ l.dropLast ++ [a], [z.frame.active], [], z.frame.active, r1.trans ?_, r2.trans ?_, by simp, by simp, .inl rfl, by simp⟩
          · have := List.isRotated_append (l := l.dropLast ++ [a] ++ [z.frame.active]) (l' := z.frame.left.reverse ++ [z.frame.target])
            simpa using this
          · have := List.isRotated_append (l := l.dropLast ++ [a]) (l' := z.frame.left.reverse ++ [z.frame.target])
            simpa [SlotFrame.replace] using this
      · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
        rw [← Option.some.inj h4] at r2
        have hL : xs = xs.dropLast ++ [a] := by
          have hne : xs ≠ [] := by rintro h; rw [h] at ha'; simp at ha'
          rw [List.getLast?_eq_some_getLast hne] at ha'
          rw [← Option.some.inj ha', List.dropLast_append_getLast hne]
        cases s with
        | left =>
          refine ⟨z.frame.left.reverse ++ [z.frame.target] ++ z.frame.right, [z.frame.active], xs.reverse, z.frame.active, r1.trans ?_, r2.trans ?_,
            fun v h => (hnew v (List.mem_reverse.1 h)).2, by simp, .inl rfl, by simp⟩
          · have := List.isRotated_append (l := z.frame.right ++ [z.frame.active]) (l' := z.frame.left.reverse ++ [z.frame.target])
            simpa using this
          · have := List.isRotated_append (l := z.frame.right ++ xs.reverse) (l' := z.frame.left.reverse ++ [z.frame.target])
            rw [hL] at this ⊢
            simpa [SlotFrame.replace, SlotFrame.sideList] using this
        | right =>
          refine ⟨z.frame.left.reverse ++ [z.frame.target] ++ z.frame.right, [z.frame.active], xs, z.frame.active, r1.trans ?_, r2.trans ?_,
            fun v h => (hnew v h).2, by simp, .inl rfl, by simp⟩
          · have := List.isRotated_append (l := z.frame.right ++ [z.frame.active]) (l' := z.frame.left.reverse ++ [z.frame.target])
            simpa using this
          · have := List.isRotated_append (l := z.frame.right ++ xs) (l' := z.frame.left.reverse ++ [z.frame.target])
            rw [hL] at this ⊢
            simpa [SlotFrame.replace, SlotFrame.sideList] using this

/-- **Two old labels which become neighbours on the survivor** meet in an end of the active edge. -/
theorem turn_after (hv : IsPeelEvent x z e) {v w : ℕ} (h : Cyc e.after.disk.boundary v w) (h1 : v ∈ z.disk.boundary) (h2 : w ∈ z.disk.boundary)
    (hn : ¬ Cyc z.disk.boundary v w) : ∃ q, Edge z q ∧ Cyc z.disk.boundary q w := by
  obtain ⟨Y, B, X, q, r1, r2, hX, hB, hq, -⟩ := frame_splice hv
  rcases splice hB (fun h' => hX v h' h1) (fun h' => hX w h' h2) (cyc_rot r2 h) with h3 | h3
  · exact absurd (cyc_rot r1.symm h3) hn
  · exact ⟨q, hq, cyc_rot r1.symm h3⟩

/-- The same for the disk which a bridge cuts off. -/
theorem turn_child (hv : IsPeelEvent x z e) {s j} (hs : e.step = .bridge s j) {v w : ℕ} (h : Cyc e.child.boundary v w)
    (hn : ¬ Cyc z.disk.boundary v w) : ∃ q, Edge z q ∧ Cyc z.disk.boundary q w := by
  obtain ⟨Y, B, X, q, r1, -, -, -, -, hc⟩ := frame_splice hv
  obtain ⟨p, C, hp, rfl, rfl⟩ := hc ⟨s, j, hs⟩
  rcases inside (Y := Y) (p := p) (q := q) h with h3 | h3
  · exact absurd (cyc_rot r1.symm h3) hn
  · exact ⟨p, hp, cyc_rot r1.symm h3⟩
end step
end CriticalFK.P2276
