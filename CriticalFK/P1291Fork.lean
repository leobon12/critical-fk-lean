import CriticalFK.P659Descend

/-! P1291: two targets in ONE map. As long as the second target is on the side `s` of the first
route, the two routes make the same steps; the side lengths differ by a constant. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1291
open I01 S03 S08 P656 P659

abbrev Side := F14.Side

/-- The frame `g` has the same active slot; its target stands at height `h` on side `s` of `f`. -/
structure Fork (s : Side) (h : ℕ) (f g : SlotFrame) : Prop where
  active : g.active = f.active
  target : (f.sideList s)[h]? = some g.target
  near : g.sideList s = (f.sideList s).drop (h + 1)
  far : g.sideList s.other = ((f.sideList s).take h).reverse ++ f.target :: f.sideList s.other

theorem Fork.lt {s h f g} (H : Fork s h f g) : h < (f.sideList s).length :=
  (List.getElem?_eq_some_iff.1 H.target).1

theorem Fork.near_length {s h f g} (H : Fork s h f g) :
    (g.sideList s).length + (h + 1) = (f.sideList s).length := by
  have := H.lt
  rw [H.near, List.length_drop]; omega

theorem Fork.far_length {s h f g} (H : Fork s h f g) :
    (g.sideList s.other).length = (f.sideList s.other).length + (h + 1) := by
  have := H.lt
  rw [H.far]; simp; omega

/-- The slots are the same cycle, read from the other target. -/
theorem Fork.rotated {s h f g} (H : Fork s h f g) : g.slots.IsRotated f.slots := by
  obtain ⟨t, a, l, r⟩ := f
  obtain ⟨t', a', l', r'⟩ := g
  obtain ⟨ha, ht, hn, hf⟩ := H
  dsimp only at ha
  subst ha
  cases s with
  | left =>
    simp only [SlotFrame.sideList, F14.Side.other] at ht hn hf
    subst hn hf
    have hl : l = l.take h ++ t' :: l.drop (h + 1) := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ht
      rw [← h2, List.cons_getElem_drop_succ, List.take_append_drop]
    have e1 : SlotFrame.slots ⟨t, a', l, r⟩ =
        (t :: l.take h) ++ (t' :: l.drop (h + 1) ++ [a'] ++ r.reverse) := by
      conv_lhs => rw [hl]
      simp [SlotFrame.slots]
    have e2 : SlotFrame.slots ⟨t', a', l.drop (h + 1), (l.take h).reverse ++ t :: r⟩ =
        (t' :: l.drop (h + 1) ++ [a'] ++ r.reverse) ++ (t :: l.take h) := by
      simp [SlotFrame.slots]
    rw [e1, e2]
    exact List.isRotated_append
  | right =>
    simp only [SlotFrame.sideList, F14.Side.other] at ht hn hf
    subst hn hf
    have hl : r = r.take h ++ t' :: r.drop (h + 1) := by
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 ht
      rw [← h2, List.cons_getElem_drop_succ, List.take_append_drop]
    have e1 : SlotFrame.slots ⟨t, a', l, r⟩ =
        (t :: l ++ [a'] ++ (r.drop (h + 1)).reverse) ++ (t' :: (r.take h).reverse) := by
      conv_lhs => rw [hl]
      simp [SlotFrame.slots]
    have e2 : SlotFrame.slots ⟨t', a', (r.take h).reverse ++ t :: l, r.drop (h + 1)⟩ =
        (t' :: (r.take h).reverse) ++ (t :: l ++ [a'] ++ (r.drop (h + 1)).reverse) := by
      simp [SlotFrame.slots]
    rw [e1, e2]
    exact List.isRotated_append

theorem side_nodup {f : SlotFrame} (hf : f.Valid) (s : Side) :
    (f.sideList s).Nodup ∧ f.active ∉ f.sideList s ∧ f.target ∉ f.sideList s ∧
      (∀ t ∈ f.sideList s, t ∉ f.sideList s.other) ∧ f.active ≠ f.target := by
  obtain ⟨t, a, l, r⟩ := f
  simp only [SlotFrame.Valid, SlotFrame.slots, List.nodup_cons, List.nodup_append,
    List.nodup_reverse, List.mem_append, List.mem_singleton, List.mem_reverse,
    not_or] at hf
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, ⟨h4, -, h5⟩, h6, h7⟩ := hf
  cases s
  · exact ⟨h4, fun h => h5 a h a rfl rfl, h1, fun u hu hv => h7 u (.inl hu) u hv rfl, Ne.symm h2⟩
  · exact ⟨h6, fun h => h7 a (.inr rfl) a h rfl, h3, fun u hu hv => h7 u (.inl hv) u hu rfl, Ne.symm h2⟩

@[simp] theorem replace_same (b : SlotFrame) (s : Side) (xs a) : (b.replace s xs a).sideList s = xs := by
  cases s <;> rfl
@[simp] theorem replace_other (b : SlotFrame) (s : Side) (xs a) :
    (b.replace s xs a).sideList s.other = b.sideList s.other := by cases s <;> rfl
@[simp] theorem replace_other' (b : SlotFrame) (s : Side) (xs a) :
    (b.replace s.other xs a).sideList s = b.sideList s := by cases s <;> rfl
@[simp] theorem replace_active (b : SlotFrame) (s : Side) (xs a) : (b.replace s xs a).active = a := by
  cases s <;> rfl
@[simp] theorem replace_target (b : SlotFrame) (s : Side) (xs a) : (b.replace s xs a).target = b.target := by
  cases s <;> rfl

theorem side_cases (s s' : Side) : s' = s ∨ s' = s.other := by cases s <;> cases s' <;> simp [F14.Side.other]

/-- **One slot instruction** for both targets. -/
theorem fork_slot {s h f g f' inst} (H : Fork s h f g) (hf : f.Valid)
    (hi : applySlot f inst = some f') (hh : h < (f'.sideList s).length)
    (hnew : ∀ s' k xs e, inst = .face s' k xs e → g.target ∉ xs) :
    ∃ g', applySlot g inst = some g' ∧ Fork s h f' g' := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := side_nodup hf s
  have hm : g.target ∈ f.sideList s := List.mem_of_getElem? H.target
  have hga : g.active ≠ g.target := by rw [H.active]; exact fun e => n2 (e ▸ hm)
  have hlt := H.lt
  have hget (i : ℕ) (hi : h < i) : (f.sideList s)[i]? ≠ some g.target := fun e => by
    obtain ⟨p1, q1⟩ := List.getElem?_eq_some_iff.1 e
    obtain ⟨p2, q2⟩ := List.getElem?_eq_some_iff.1 H.target
    have := n1.getElem_inj_iff.1 (q1.trans q2.symm)
    omega
  have hfar (u : ℕ) (hu : u ∈ f.sideList s.other) : u ≠ g.target := fun e => n4 _ hm (e ▸ hu)
  set A := ((f.sideList s).take h).reverse ++ [f.target] with hA
  have hAl : A.length = h + 1 := by simp [hA]; omega
  have hfar' : g.sideList s.other = A ++ f.sideList s.other := by rw [H.far, hA]; simp
  cases inst with
  | bridge s' j p =>
    change bridgeSlots f s' j p = some f' at hi
    change ∃ g', bridgeSlots g s' j p = some g' ∧ _
    rw [P160.bridge_eq] at hi ⊢
    rw [ite_eq_right n5] at hi
    split_ifs at hi with h2
    simp only [Option.bind_eq_some_iff] at hi
    obtain ⟨d, hd, a, ha, hi⟩ := hi
    split_ifs at hi with h3
    obtain ⟨rfl, h3, h4⟩ := h3
    cases hi
    rw [ite_eq_right hga]
    rcases side_cases s s' with rfl | rfl
    · rw [replace_same, List.length_take] at hh
      set m := (f.sideList s').length
      have hl := H.near_length
      rw [ite_eq_left (show j + 2 ≤ (g.sideList s').length by omega)]
      have e1 : (g.sideList s')[(g.sideList s').length - j - 1]? = some d := by
        rw [H.near, List.getElem?_drop, ← hd, List.length_drop]; congr 1; omega
      have e2 : (g.sideList s')[(g.sideList s').length - j - 2]? = some a := by
        rw [H.near, List.getElem?_drop, ← ha, List.length_drop]; congr 1; omega
      rw [e1, e2]
      have k1 : d ≠ g.target := fun e => hget (m - j - 1) (by omega) (e ▸ hd)
      have k2 : a ≠ g.target := fun e => hget (m - j - 2) (by omega) (e ▸ ha)
      refine ⟨_, by simp only [Option.bind_some]; exact ite_eq_left ⟨trivial, k1, k2⟩, ⟨by simp, ?_, ?_, ?_⟩⟩
      · rw [replace_same, replace_target, List.getElem?_take_of_lt (by omega)]; exact H.target
      · rw [replace_same, replace_same, H.near, List.drop_take, List.length_drop]; congr 1; omega
      · rw [replace_other, replace_other, replace_same, replace_target, H.far, List.take_take]
        congr 4; omega
    · set m := (f.sideList s.other).length
      have hl : (g.sideList s.other).length = m + (h + 1) := H.far_length
      rw [ite_eq_left (show j + 2 ≤ (g.sideList s.other).length by omega)]
      have e1 : (g.sideList s.other)[(g.sideList s.other).length - j - 1]? = some d := by
        rw [hl, hfar', List.getElem?_append_right (by omega), ← hd]; congr 1; omega
      have e2 : (g.sideList s.other)[(g.sideList s.other).length - j - 2]? = some a := by
        rw [hl, hfar', List.getElem?_append_right (by omega), ← ha]; congr 1; omega
      rw [e1, e2]
      refine ⟨_, by simp only [Option.bind_some]; exact ite_eq_left ⟨trivial, hfar _ (List.mem_of_getElem? hd),
        hfar _ (List.mem_of_getElem? ha)⟩, ⟨by simp, ?_, ?_, ?_⟩⟩
      · rw [replace_other', replace_target]; exact H.target
      · rw [replace_other', replace_other']; exact H.near
      · rw [replace_same, replace_same, replace_other', replace_target, hl, hfar',
          List.take_append, List.take_of_length_le (by omega), hAl,
          show m + (h + 1) - j - 2 - (h + 1) = m - j - 2 by omega, hA]
        simp only [List.append_assoc, List.singleton_append]
  | face s' k xs co =>
    have hx := hnew s' k xs co rfl
    change faceSlots f s' k xs co = some f' at hi
    change ∃ g', faceSlots g s' k xs co = some g' ∧ _
    rw [P160.face_eq] at hi ⊢
    rw [ite_eq_right n5] at hi
    rw [ite_eq_right hga]
    by_cases hk : k = 1
    · rw [ite_eq_left hk] at hi ⊢
      split_ifs at hi with h3
      rw [ite_eq_left h3]
      obtain ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.1 hi
      split_ifs at hi with h4
      cases hi
      rcases side_cases s s' with rfl | rfl
      · rw [replace_same, List.length_dropLast] at hh
        have e1 : (g.sideList s').getLast? = some a := by
          rw [H.near, List.getLast?_drop, ite_eq_right (by omega), ha]
        have k2 : a ≠ g.target := fun e => hget ((f.sideList s').length - 1) (by omega)
          (by rw [← List.getLast?_eq_getElem?, ha, e])
        rw [e1]
        refine ⟨_, by simp only [Option.bind_some]; exact ite_eq_right k2, ⟨by simp, ?_, ?_, ?_⟩⟩
        · rw [replace_same, replace_target, List.dropLast_eq_take, List.getElem?_take_of_lt hh]
          exact H.target
        · rw [replace_same, replace_same, H.near, List.dropLast_eq_take, List.dropLast_eq_take,
            List.drop_take, List.length_drop]; congr 1; omega
        · rw [replace_other, replace_other, replace_same, replace_target, H.far,
            List.dropLast_eq_take, List.take_take]
          congr 4; omega
      · have hne : f.sideList s.other ≠ [] := by rintro h0; simp [h0] at ha
        have e1 : (g.sideList s.other).getLast? = some a := by
          rw [hfar', List.getLast?_append_of_ne_nil _ hne, ha]
        rw [e1]
        refine ⟨_, by simp only [Option.bind_some]; exact ite_eq_right (hfar _ (List.mem_of_getLast? ha)),
          ⟨by simp, ?_, ?_, ?_⟩⟩
        · rw [replace_other', replace_target]; exact H.target
        · rw [replace_other', replace_other']; exact H.near
        · rw [replace_same, replace_same, replace_other', replace_target, hfar',
            List.dropLast_append_of_ne_nil hne, hA]
          simp
    · rw [ite_eq_right hk] at hi ⊢
      split_ifs at hi with h3
      rw [ite_eq_left ⟨h3.1, h3.2.1, hx⟩]
      obtain ⟨a, ha, hi⟩ := Option.bind_eq_some_iff.1 hi
      cases hi
      rw [ha]
      refine ⟨_, rfl, ?_⟩
      rcases side_cases s s' with rfl | rfl
      · refine ⟨by simp, ?_, ?_, ?_⟩
        · rw [replace_same, replace_target, List.getElem?_append_left hlt]; exact H.target
        · rw [replace_same, replace_same, H.near, List.drop_append_of_le_length (by omega)]
        · rw [replace_other, replace_other, replace_same, replace_target, H.far,
            List.take_append_of_le_length (by omega)]
      · refine ⟨by simp, ?_, ?_, ?_⟩
        · rw [replace_other', replace_target]; exact H.target
        · rw [replace_other', replace_other']; exact H.near
        · rw [replace_same, replace_same, replace_other', replace_target, hfar', hA]
          simp

end CriticalFK.P1291
