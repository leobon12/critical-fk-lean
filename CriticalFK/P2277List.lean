import CriticalFK.P2246Near

/-! P2277: one step of a peeling and two labels which are neighbours on the rim (`step_next`): if both stay on one side they stay neighbours, and they do not go to different sides. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2277
open I01 S03 S08 P1856 P2051 P2052 P2129 P2246

/-! ### Lists -/
theorem cyc_rot {l l' : List ℕ} (h : l ~r l') {v w} (hc : Cyc l v w) : Cyc l' v w := by
  obtain ⟨n, rfl⟩ := h.symm
  exact cyc_rotate hc

/-- A part of a cyclic word which is kept. -/
theorem cyc_keep {A X : List ℕ} (Y : List ℕ) (hX : X ≠ []) (hn : (A ++ X).Nodup) {v w} (hv : v ∈ A) (hw : w ∈ A) (h : Cyc (A ++ X) v w) : Cyc (A ++ Y) v w := by
  obtain ⟨i, h1, h2⟩ := h
  have hl : 0 < X.length := List.length_pos_iff.2 hX
  obtain ⟨a, ha, h3⟩ := List.getElem_of_mem hv
  obtain ⟨b, hb, h4⟩ := List.getElem_of_mem hw
  have e1 := place_eq hn h1 (by rw [List.getElem?_append_left ha, List.getElem?_eq_getElem ha, h3] : (A ++ X)[a]? = some v)
  have e2 := place_eq hn h2 (by rw [List.getElem?_append_left hb, List.getElem?_eq_getElem hb, h4] : (A ++ X)[b]? = some w)
  subst e1
  rw [Nat.mod_eq_of_lt (by rw [List.length_append]; omega)] at e2
  refine cyc_step (i := i) ?_ ?_
  · rw [List.getElem?_append_left ha, List.getElem?_eq_getElem ha, h3]
  · rw [e2, List.getElem?_append_left hb, List.getElem?_eq_getElem hb, h4]

/-- Two parts which are kept apart. -/
theorem cyc_apart {A C : List ℕ} {x y : ℕ} (hn : (A ++ (x :: (C ++ [y]))).Nodup) {v w} (hv : v ∈ A) (hw : w ∈ C) : ¬ Cyc (A ++ (x :: (C ++ [y]))) v w := by
  rintro ⟨i, h1, h2⟩
  obtain ⟨a, ha, h3⟩ := List.getElem_of_mem hv
  obtain ⟨b, hb, h4⟩ := List.getElem_of_mem hw
  have e1 := place_eq hn h1 (by rw [List.getElem?_append_left ha, List.getElem?_eq_getElem ha, h3] : (A ++ (x :: (C ++ [y])))[a]? = some v)
  have e2 := place_eq hn h2 (by
    rw [List.getElem?_append_right (by omega), show A.length + 1 + b - A.length = b + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_left hb,
      List.getElem?_eq_getElem hb, h4] : (A ++ (x :: (C ++ [y])))[A.length + 1 + b]? = some w)
  subst e1
  rw [Nat.mod_eq_of_lt (by simp; omega)] at e2
  omega

theorem rot_swap (A B : List ℕ) : (A ++ B) ~r (B ++ A) := List.isRotated_append

/-- What a step does with a cyclic word. -/
theorem word_step {l a c A C : List ℕ} {x y : ℕ} (hn : l.Nodup) (hl : l ~r (A ++ (x :: (C ++ [y])))) (ha : a ~r A) (hc : c = C) {v w} (h : Cyc l v w) :
    (v ∈ a → w ∈ a → Cyc a v w) ∧ (v ∈ c → w ∈ c → Cyc c v w) ∧ (v ∈ a → w ∉ c) ∧ (v ∈ c → w ∉ a) := by
  subst hc
  have hn1 := hl.nodup_iff.1 hn
  have h1 := cyc_rot hl h
  have hl2 : (A ++ (x :: (c ++ [y]))) ~r (c ++ (y :: (A ++ [x]))) := by
    have := rot_swap (A ++ [x]) (c ++ [y])
    simpa using this
  have hn2 := hl2.nodup_iff.1 hn1
  have h2 := cyc_rot hl2 h1
  refine ⟨fun hv hw => ?_, fun hv hw => ?_, fun hv hw => ?_, fun hv hw => ?_⟩
  · have := cyc_keep [] (by simp) hn1 (ha.mem_iff.1 hv) (ha.mem_iff.1 hw) h1
    rw [List.append_nil] at this
    exact cyc_rot ha.symm this
  · have := cyc_keep [] (by simp) hn2 hv hw h2
    rwa [List.append_nil] at this
  · exact cyc_apart hn1 (ha.mem_iff.1 hv) hw h1
  · exact cyc_apart hn2 hv (ha.mem_iff.1 hw) h2

/-! ### Frames -/
theorem rim_rot {n : ℕ+} {M : ST1.Decorated n} {z : PeelState M} (hz : z.Valid) : z.disk.boundary ~r (z.frame.right ++ [z.frame.active] ++ z.frame.left.reverse ++ [z.frame.target]) := by
  obtain ⟨-, -, i, hi⟩ := hz
  exact ⟨i, by rw [← hi, P656.slots_reverse]⟩

theorem cut_list {l : List ℕ} {j p a : ℕ} (h : j + 2 ≤ l.length) (h1 : l[l.length - j - 1]? = some p) (h2 : l[l.length - j - 2]? = some a) :
    l = l.take (l.length - j - 2) ++ (a :: p :: l.drop (l.length - j)) := by
  obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 h1
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 h2
  conv_lhs => rw [← List.take_append_drop (l.length - j - 2) l, List.drop_eq_getElem_cons b1, b2]
  congr 2
  rw [show l.length - j - 2 + 1 = l.length - j - 1 by omega, List.drop_eq_getElem_cons a1, a2]
  congr 2; omega

variable {k : ℕ} {x : FiniteSample k} {z : PeelState (ST1.representative x.1.1)} {e : PeelEvent (ST1.representative x.1.1)}

/-- A bridge. -/
theorem bridge_word (hv : IsPeelEvent x z e) {s j} (hs : e.step = .bridge s j) : ∃ (A C : List ℕ) (p q : ℕ), z.disk.boundary ~r (A ++ (p :: (C ++ [q]))) ∧ e.after.disk.boundary ~r A ∧ e.child.boundary = C := by
  have hc := P799.bridgeBoundaries_of _ x z e hv s j hs
  have r1 := rim_rot hv.1
  have r2 := rim_rot hv.2.1
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hs hc r2; subst hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  cases ins with
  | face => exact h5.elim
  | bridge s' j' p =>
    obtain ⟨rfl, rfl, -⟩ := h5
    change bridgeSlots _ _ _ _ = _ at h4
    rw [P160.bridge_eq] at h4
    split_ifs at h4 with h0 h1
    obtain ⟨d, g1, h4⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨a, g2, h4⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at h4
    have h4 := Option.some.inj h4
    dsimp only at h4 ⊢
    rw [← h4] at r2
    have hL := cut_list h1 g1 g2
    generalize z.frame = b at *
    rcases b with ⟨t, a0, l, r⟩
    cases s
    · simp only [SlotFrame.sideList, SlotFrame.replace, P799.bridgeList, ite_true] at hL r1 r2 hc ⊢
      generalize l.take (l.length - j - 2) = l' at *
      generalize l.drop (l.length - j) = D at *
      refine ⟨a :: (l'.reverse ++ [t] ++ r), D.reverse, a0, d, r1.trans ?_, r2.trans ?_, hc⟩
      · rw [hL]
        have := rot_swap (r ++ a0 :: (D.reverse ++ [d])) (a :: (l'.reverse ++ [t]))
        simpa using this
      · have := rot_swap r (a :: (l'.reverse ++ [t]))
        simpa using this
    · simp only [SlotFrame.sideList, SlotFrame.replace, P799.bridgeList, reduceCtorEq, ite_false] at hL r1 r2 hc ⊢
      generalize r.take (r.length - j - 2) = r' at *
      generalize r.drop (r.length - j) = D at *
      refine ⟨l.reverse ++ [t] ++ r' ++ [a], D, d, a0, r1.trans ?_, r2.trans ?_, hc⟩
      · rw [hL]
        have := rot_swap (r' ++ a :: d :: (D ++ [a0])) (l.reverse ++ [t])
        simpa using this
      · have := rot_swap (r' ++ [a]) (l.reverse ++ [t])
        simpa using this

/-- A face. -/
theorem face_word (hv : IsPeelEvent x z e) {s runs} (hs : e.step = .face s runs) : ∃ (A Y : List ℕ), z.disk.boundary ~r (A ++ [z.frame.active]) ∧ e.after.disk.boundary ~r (A ++ Y) := by
  have r1 := rim_rot hv.1
  have r2 := rim_rot hv.2.1
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hs r2; subst hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  cases ins with
  | bridge => exact h5.elim
  | face s' k' xs o =>
    change faceSlots _ _ _ _ _ = _ at h4
    rw [P160.face_eq] at h4
    dsimp only at h4 ⊢
    split_ifs at h4 with h0 h1 h2 h3
    · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
      split_ifs at h4
      rw [← Option.some.inj h4] at r2
      have hL : z.frame.sideList s' = (z.frame.sideList s').dropLast ++ [a] := by
        have hne : z.frame.sideList s' ≠ [] := by rintro h; rw [h] at ha'; simp at ha'
        rw [List.getLast?_eq_some_getLast hne] at ha'
        conv_lhs => rw [← List.dropLast_append_getLast hne]
        rw [Option.some.inj ha']
      generalize z.frame = b at *
      rcases b with ⟨t, a0, l, r⟩
      cases s'
      · simp only [SlotFrame.sideList, SlotFrame.replace] at hL r1 r2 ⊢
        generalize l.dropLast = l' at *
        refine ⟨a :: (l'.reverse ++ [t] ++ r), [], r1.trans ?_, r2.trans ?_⟩
        · rw [hL]
          have := rot_swap (r ++ [a0]) (a :: (l'.reverse ++ [t]))
          simpa using this
        · have := rot_swap r (a :: (l'.reverse ++ [t]))
          simpa using this
      · simp only [SlotFrame.sideList, SlotFrame.replace] at hL r1 r2 ⊢
        generalize r.dropLast = r' at *
        refine ⟨l.reverse ++ [t] ++ r' ++ [a], [], r1.trans ?_, r2.trans ?_⟩
        · rw [hL]
          have := rot_swap (r' ++ [a] ++ [a0]) (l.reverse ++ [t])
          simpa using this
        · have := rot_swap (r' ++ [a]) (l.reverse ++ [t])
          simpa using this
    · obtain ⟨a, ha', h4⟩ := Option.bind_eq_some_iff.1 h4
      rw [← Option.some.inj h4] at r2
      generalize z.frame = b at *
      rcases b with ⟨t, a0, l, r⟩
      cases s'
      · simp only [SlotFrame.sideList, SlotFrame.replace] at r1 r2 ⊢
        refine ⟨l.reverse ++ [t] ++ r, a :: xs.dropLast.reverse, r1.trans ?_, r2.trans ?_⟩
        · have := rot_swap (r ++ [a0]) (l.reverse ++ [t])
          simpa using this
        · have := rot_swap (r ++ a :: xs.dropLast.reverse) (l.reverse ++ [t])
          simpa using this
      · simp only [SlotFrame.sideList, SlotFrame.replace] at r1 r2 ⊢
        refine ⟨l.reverse ++ [t] ++ r, xs.dropLast ++ [a], r1.trans ?_, r2.trans ?_⟩
        · have := rot_swap (r ++ [a0]) (l.reverse ++ [t])
          simpa using this
        · have := rot_swap (r ++ xs.dropLast ++ [a]) (l.reverse ++ [t])
          simpa using this

theorem step_cyc (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {v w} (h : Cyc z.disk.boundary v w) :
    (v ∈ e.after.disk.boundary → w ∈ e.after.disk.boundary → Cyc e.after.disk.boundary v w) ∧ (v ∈ e.child.boundary → w ∈ e.child.boundary → Cyc e.child.boundary v w) ∧
      (v ∈ e.after.disk.boundary → w ∉ e.child.boundary) ∧ (v ∈ e.child.boundary → w ∉ e.after.disk.boundary) := by
  have hn := P656.boundary_nodup _ hv.1.1
  cases hs : e.step with
  | bridge s j =>
    obtain ⟨A, C, p, q, h1, h2, h3⟩ := bridge_word hv hs
    exact word_step hn h1 h2 h3 h
  | face s runs =>
    obtain ⟨A, Y, h1, h2⟩ := face_word hv hs
    have hnew := P961.face_child_new hv (P799.oldBoundary_of_subset hv.1.1 fun _ h => h) hs
    have ha : z.frame.active ∉ e.after.disk.boundary := fun h' => by
      obtain ⟨d, -, h5⟩ := P1312.mem_boundary.1 h'
      exact (P874.event_split hx.good hv).slot _ (.inr ⟨d, rfl⟩) h5
    have key : ∀ {u}, u ∈ z.disk.boundary → u ∈ e.after.disk.boundary → u ∈ A := fun {u} g1 g2 => by
      rcases List.mem_append.1 (h1.mem_iff.1 g1) with g | g
      · exact g
      · rw [List.mem_singleton.1 g] at g2; exact absurd g2 ha
    refine ⟨fun g1 g2 => ?_, fun g1 => absurd h.mem (hnew _ g1), fun _ g2 => absurd h.mem' (hnew _ g2), fun g1 => absurd h.mem (hnew _ g1)⟩
    exact cyc_rot h2.symm (cyc_keep Y (by simp) (h1.nodup_iff.1 hn) (key h.mem g1) (key h.mem' g2) (cyc_rot h1 h))

/-- **One step and two neighbours.** -/
theorem step_next (hx : P872.Exact z.disk) (hv : IsPeelEvent x z e) {d v w} (h : Next d z.disk.boundary v w) :
    (v ∈ e.after.disk.boundary → w ∈ e.after.disk.boundary → Next d e.after.disk.boundary v w) ∧ (v ∈ e.child.boundary → w ∈ e.child.boundary → Next d e.child.boundary v w) ∧
      (v ∈ e.after.disk.boundary → w ∉ e.child.boundary) ∧ (v ∈ e.child.boundary → w ∉ e.after.disk.boundary) := by
  cases d with
  | true => exact step_cyc hx hv h
  | false =>
    obtain ⟨h1, h2, h3, h4⟩ := step_cyc hx hv h
    exact ⟨fun a b => h1 b a, fun a b => h2 b a, fun a b => h4 b a, fun a b => h3 b a⟩
end CriticalFK.P2277
