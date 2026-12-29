import CriticalFK.P1492Par

/-! P1492: `Par` for a ring, and for every drawn step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1492
open I01 S03 ST1 P490 P506 P1487

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem first_iff (M : ST1.Decorated n) (t : Flag n) : (∃ u, tutteNext M (.inl t) = .inl u) ↔ t.2 = decide (¬ P84.Occ M t) := by
  change (∃ u, (if t.2 = decide (t.1.1 ∉ M.2) then Sum.inl (seam M t) else Sum.inr (triangleOf M t) : TutteSide M) = .inl u) ↔ _
  by_cases h : t.2 = decide (t.1.1 ∉ M.2)
  · rw [ite_eq_left h]; exact ⟨fun _ => h, fun _ => ⟨_, rfl⟩⟩
  · rw [ite_eq_right h]; exact ⟨fun ⟨_, h⟩ => (nomatch h), fun h' => (h h').elim⟩

theorem bit_eq {b b' : Bool} {p p' : Prop} (h : p ↔ p') (h1 : b = decide (¬ p) ↔ b' = decide (¬ p')) : b = b' := by
  obtain rfl : p = p' := propext h
  revert h1
  generalize decide (¬ p) = d
  cases b <;> cases b' <;> cases d <;> simp

section
variable {T C E : EmbeddedDisk M} {k : ℕ} {w : List Bool} {rt : Bool → TutteSide M} {lk : Fin w.length × Bool → TutteSide M}

/-- The triangle of a link. -/
theorem FaceAt.tri (h : FaceAt T C E k w rt lk) {i b t} (ht : lk (i, b) = .inl t) :
    lk (i, !b) = .inl (seam M t) ∧ tutteNext M (lk (i, !w[i])) = bs M t ∧ ((∃ u, tutteNext M (.inl t) = .inl u) ↔ b = w[i]) := by
  by_cases hb : b = w[i]
  · subst hb
    obtain ⟨u, hu⟩ := h.inl (i, !w[i])
    have h1 := h.next i
    rw [ht, hu] at h1
    rcases P84.next_cases M t with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [g1] at h1
      rw [hu, ← h1]
      exact ⟨rfl, g2, iff_of_true ⟨_, g1⟩ rfl⟩
    · rw [g1] at h1; cases h1
  · have hb' : b = !w[i] := by revert hb; cases b <;> cases w[i] <;> simp
    obtain ⟨u, hu⟩ := h.inl (i, w[i])
    have h1 := h.next i
    rw [hu, ← hb', ht] at h1
    rcases P84.next_cases M u with ⟨g1, g2⟩ | ⟨g1, g2⟩
    · rw [g1] at h1
      have h2 : t = seam M u := (Sum.inl.inj h1).symm
      have h3 : u = seam M t := by rw [h2]; exact (P70.seam_involutive M u).symm
      have h4 : tutteNext M (.inl t) = bs M t := by rw [h2, g2]; exact congrArg Sum.inr (P70.triangleOf_seam M u).symm
      refine ⟨?_, ?_, iff_of_false (by rw [h4]; exact fun ⟨_, h⟩ => nomatch h) hb⟩
      · rw [hb', Bool.not_not, hu, ← h3]
      · rw [← hb', ht, h4]
    · rw [g1] at h1; cases h1

/-- The state of the edge of a link flag is the colour of its base. -/
theorem FaceAt.occ (h : FaceAt T C E k w rt lk) (hC : DiskGeometry C) (hE : DiskGeometry E) (hb : E.blue = T.blue) {i b t}
    (ht : lk (i, b) = .inl t) : decide (P84.Occ M t) = bif w[i] then T.blue else C.blue := by
  rw [← P84.base_color M t]
  change P70.sideColor M (bs M t) = _
  rw [← (h.tri ht).2.1]
  cases hw : w[i] with
  | true =>
    have hw' := hw
    by_cases h0 : ct w true i.val = 0
    · have := h.base0 i hw h0
      rw [hw] at this; rw [this]; exact h.root.color true
    · have := h.baseE i hw h0
      rw [hw] at this; exact (sd_color hE this).trans hb
  | false =>
    have := h.baseC i hw
    rw [hw] at this; exact sd_color hC this

end

/-- The slots of the next polygon after a right ring. -/
theorem right_ring_sd {E₀ E : EmbeddedDisk M} {k : ℕ} (hk : 0 < k) (hr : EmbeddedReroot E₀ E (ringRoot .right k E.filling.1)) {i : ℕ}
    (hi : i < E.filling.1) : ∃ j, sd E i = sd E₀ j ∧ (i + k < E.filling.1 + 2 ∧ 2 ≤ i + k ∧ j + 2 = i + k ∨
      i + k < 2 ∧ j + 1 = E.filling.1 ∨ E.filling.1 + 2 ≤ i + k ∧ i + k < 2 * E.filling.1 + 2 ∧ j + E.filling.1 + 2 = i + k ∨
        2 * E.filling.1 + 2 ≤ i + k) := by
  obtain ⟨-, a2, -, a3⟩ := reroot_sd hr
  have h1 : sd E i = sd E₀ ((i + (k + E.filling.1 - 2)) % E.filling.1) := by
    rw [a3 i hi, ← a2]
    simp only [ringRoot, reduceCtorEq, ite_false]
    rw [Nat.add_mod_mod]
  refine ⟨_, h1, ?_⟩
  rcases Nat.lt_or_ge (i + k) (E.filling.1 + 2) with g | g
  · rcases Nat.lt_or_ge (i + k) 2 with g1 | g1
    · refine .inr (.inl ⟨g1, ?_⟩)
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · refine .inl ⟨g, g1, ?_⟩
      rw [show i + (k + E.filling.1 - 2) = (i + k - 2) + E.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rcases Nat.lt_or_ge (i + k) (2 * E.filling.1 + 2) with g1 | g1
    · refine .inr (.inr (.inl ⟨g, g1, ?_⟩))
      rw [show i + (k + E.filling.1 - 2) = (i + k - 2 - E.filling.1) + E.filling.1 + E.filling.1 by omega,
        Nat.add_mod_right, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
    · exact .inr (.inr (.inr g1))

section Face
variable {T C E E₀ : EmbeddedDisk M} {T' C' E' E₀' : EmbeddedDisk M'} {l r l₁ r₁ k : ℕ} {w : List Bool}
  {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} {lk : Fin w.length × Bool → TutteSide M} {lk' : Fin w.length × Bool → TutteSide M'}

theorem FaceAt.pcs (h : FaceAt T C E k w rt lk) : Pcs T C rt lk := ⟨h.root, h.inl, h.rtC, h.lkC, h.lkInj⟩

theorem link_tri (h : FaceAt T C E₀ k w rt lk) (h' : FaceAt T' C' E₀' k w rt' lk') (i : Fin w.length) :
    TriOf (SR C C' rt rt' lk lk') (tutteNext M (lk (i, !w[i]))) (tutteNext M' (lk' (i, !w[i]))) := by
  obtain ⟨t, ht⟩ := h.inl (i, true)
  obtain ⟨t', ht'⟩ := h'.inl (i, true)
  exact ⟨t, t', (h.tri ht).2.1.symm, (h'.tri ht').2.1.symm, .inr (.inr ⟨_, ht.symm, ht'.symm⟩)⟩

/-- Everything except the bookkeeping of the slots. -/
theorem face_par (gC : DiskGeometry C) (gC' : DiskGeometry C') (gE : DiskGeometry E₀) (gE' : DiskGeometry E₀')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (hT : T.blue = T'.blue) (bE : E₀.blue = T.blue) (bE' : E₀'.blue = T'.blue)
    (h : FaceAt T C E₀ k w rt lk) (h' : FaceAt T' C' E₀' k w rt' lk')
    (rE : range E.dart = range E₀.dart) (rE' : range E'.dart = range E₀'.dart) (p : 0 < T.filling.1) (p' : 0 < T'.filling.1)
    (news : ∀ m, m + 1 < k → ∀ s s', sd E₀ m = some s → sd E₀' m = some s' → SP E E' l₁ r₁ s s')
    (out : ∀ {s s'}, SP T T' l r s s' → (s = rt false ∧ s' = rt' false) ∨ SP E E' l₁ r₁ s s')
    (inn : ∀ {s s'}, SP E E' l₁ r₁ s s' → SP T T' l r s s' ∨ ∃ m, m + 1 < k ∧ sd E₀ m = some s ∧ sd E₀' m = some s') :
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' lk lk') := by
  have hp := h.pcs
  have hp' := h'.pcs
  have hd : C'.filling.1 = C.filling.1 := by rw [hf]
  have onw : 0 < ct w true w.length := by rw [h.countT]; exact h.one
  have hC : ∀ i, w[i] = false → ∃ m < C.filling.1, sd C m = some (tutteNext M (lk (i, !w[i]))) ∧
      sd C' m = some (tutteNext M' (lk' (i, !w[i]))) := fun i hi => by
    have h1 := ct_lt hi
    rw [h.countF] at h1
    have h2 := h'.baseC i hi
    rw [hd] at h2
    exact ⟨_, Nat.mod_lt _ (by omega), h.baseC i hi, h2⟩
  refine ⟨SR.right gC hp, SR.left gC' hp', ?_, SR.kind gC gC' hp hp', ?_, ?_, ?_, ?_, fun h => (out h).imp_left fun h => .inr (.inl ⟨_, h⟩),
    ?_, ?_, ?_, ?_, rE ▸ h.subE, rE' ▸ h'.subE⟩
  · rintro s s' (g | ⟨b, rfl, rfl⟩ | ⟨⟨i, b⟩, rfl, rfl⟩)
    · exact .inl (g.flip gC gC')
    · exact .inr (.inl ⟨!b, h.root.flip b, h'.root.flip b⟩)
    · cases b
      · exact .inr (.inr ⟨_, h.flip0 i, h'.flip0 i⟩)
      · exact .inr (.inr ⟨_, h.flip1 i, h'.flip1 i⟩)
  · intro t t' g
    rcases g.inl_cases hp with g | ⟨⟨i, b⟩, g, g'⟩
    · exact (g.flag gC gC' hb).1
    · have e1 := h.occ gC gE bE g.symm
      have e2 := h'.occ gC' gE' bE' g'.symm
      rw [← hT, ← hb, ← e1, decide_eq_decide] at e2
      have e3 := (h.tri g.symm).2.2.trans (h'.tri g'.symm).2.2.symm
      rw [first_iff, first_iff] at e3
      refine ⟨?_, e2.symm⟩
      exact bit_eq e2.symm (by convert e3)
  · intro t t' g
    rcases g.inl_cases hp with g | ⟨⟨i, b⟩, g, g'⟩
    · exact .inl (g.flag gC gC' hb).2.1
    · exact .inr (.inr ⟨(i, !b), (h.tri g.symm).1.symm, (h'.tri g'.symm).1.symm⟩)
  · intro t t' g
    rcases g.inl_cases hp with g | ⟨⟨i, b⟩, g, g'⟩
    · exact .inl (.inl (g.flag gC gC' hb).2.2)
    · rw [← (h.tri g.symm).2.1, ← (h'.tri g'.symm).2.1]
      cases hw : w[i] with
      | false =>
        obtain ⟨m, hm, h1, h2⟩ := hC i hw
        obtain ⟨u, u', e1, e2, h3⟩ := RC.slot hf hm
        rw [h1] at e1; rw [h2] at e2; cases e1; cases e2
        rw [hw] at h3
        exact .inl (.inl h3)
      | true =>
        by_cases h0 : ct w true i.val = 0
        · have h1 := h.base0 i hw h0
          have h2 := h'.base0 i hw h0
          rw [hw] at h1 h2
          exact .inl (.inr (.inl ⟨true, h1, h2⟩))
        · have h1 := h.baseE i hw h0
          have h2 := h'.baseE i hw h0
          rw [hw] at h1 h2
          have h3 := ct_lt hw
          rw [h.countT] at h3
          exact .inr (news _ (by omega) _ _ h1 h2)
  · rintro q q' (g | ⟨b, h1, h2⟩ | ⟨y, h1, -⟩)
    · rcases g.base gC gC' hb with g | ⟨m, hm, h1, h2⟩
      · exact .inl (g.mono fun _ _ h => .inl h)
      · obtain ⟨i, hi, hc⟩ := ct_surj (w := w) (b := false) (c := (C.filling.1 - m) % C.filling.1)
          (by rw [h.countF]; exact Nat.mod_lt _ (by omega))
        have hm' : (C.filling.1 - (C.filling.1 - m) % C.filling.1) % C.filling.1 = m := by
          rcases Nat.eq_zero_or_pos m with rfl | h0
          · simp
          · rw [Nat.mod_eq_of_lt (show C.filling.1 - m < C.filling.1 by omega), show C.filling.1 - (C.filling.1 - m) = m by omega,
              Nat.mod_eq_of_lt hm]
        have g1 := h.baseC i hi
        have g2 := h'.baseC i hi
        rw [hd, hc, hm', h2] at g2
        rw [hc, hm', h1] at g1
        rw [Option.some.inj g1, Option.some.inj g2]
        exact .inl (link_tri h h' i)
    · cases b
      · rw [h1, h2]
        exact .inr ⟨0, 0, p, p', h.root.zero, h'.root.zero, .inl ⟨rfl, Nat.zero_le _⟩⟩
      · obtain ⟨i, hi, hc⟩ := ct_surj onw
        rw [h1, h2, ← h.base0 i hi hc, ← h'.base0 i hi hc]
        exact .inl (link_tri h h' i)
    · obtain ⟨t, ht⟩ := h.inl y
      rw [ht] at h1; cases h1
  · intro s s' g
    rcases inn g with g | ⟨m, hm, h1, h2⟩
    · exact .inl g
    · obtain ⟨i, hi, hc⟩ := ct_surj (w := w) (b := true) (c := m + 1) (by rw [h.countT]; exact hm)
      have g1 := h.baseE i hi (by omega)
      have g2 := h'.baseE i hi (by omega)
      rw [hc, Nat.add_sub_cancel, h1] at g1
      rw [hc, Nat.add_sub_cancel, h2] at g2
      rw [Option.some.inj g1, Option.some.inj g2]
      exact .inr (link_tri h h' i)
  · rw [rE, rE']
    rintro s s' (g | ⟨b, rfl, rfl⟩ | ⟨y, rfl, rfl⟩)
    · exact ⟨h.subC g.mem.1, h'.subC g.mem.2, disjoint_left.1 h.disj g.mem.1, disjoint_left.1 h'.disj g.mem.2⟩
    · exact ⟨h.root.mem b, h'.root.mem b, h.rtE b, h'.rtE b⟩
    · exact ⟨h.lkT y, h'.lkT y, h.lkE y, h'.lkE y⟩
  · rintro _ ⟨a, rfl⟩ h2
    rw [rE] at h2
    rcases h.cover a with ⟨c, hc⟩ | h1 | ⟨b, h1⟩ | ⟨y, h1⟩
    · obtain ⟨s', hs⟩ := RC.total hf c
      exact ⟨s', hc ▸ .inl hs⟩
    · exact (h2 h1).elim
    · exact ⟨_, .inr (.inl ⟨b, h1, rfl⟩)⟩
    · exact ⟨_, .inr (.inr ⟨y, h1, rfl⟩)⟩
  · rintro _ ⟨a, rfl⟩ h2
    rw [rE'] at h2
    rcases h'.cover a with ⟨c, hc⟩ | h1 | ⟨b, h1⟩ | ⟨y, h1⟩
    · obtain ⟨s', hs⟩ := RC.total' hf c
      exact ⟨s', hc ▸ .inl hs⟩
    · exact (h2 h1).elim
    · exact ⟨_, .inr (.inl ⟨b, rfl, h1⟩)⟩
    · exact ⟨_, .inr (.inr ⟨y, rfl, h1⟩)⟩

theorem left_ring_par (gC : DiskGeometry C) (gC' : DiskGeometry C') (gE : DiskGeometry E₀) (gE' : DiskGeometry E₀')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (hT : T.blue = T'.blue) (bE : E₀.blue = T.blue) (bE' : E₀'.blue = T'.blue)
    (h : FaceAt T C E₀ k w rt lk) (h' : FaceAt T' C' E₀' k w rt' lk')
    (hr : EmbeddedReroot E₀ E (ringRoot .left k E.filling.1)) (hr' : EmbeddedReroot E₀' E' (ringRoot .left k E'.filling.1))
    (u : l + r < T.filling.1) (u' : l + r < T'.filling.1) (e1 : l₁ + 2 = l + k) (e2 : r₁ = r) :
    ∃ R, Par T E T' E' l r l₁ r₁ R := by
  have hk := h.one
  have p := h.per
  have p' := h'.per
  obtain ⟨a1, a2, -, a3⟩ := reroot_sd hr
  obtain ⟨a1', a2', -, a3'⟩ := reroot_sd hr'
  have o := h.outer
  have o' := h'.outer
  have a4 : ∀ m < E.filling.1, sd E m = sd E₀ m := fun m hm => by
    rw [a3 m hm]; simp only [ringRoot, ite_true, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega)]
  have a4' : ∀ m < E'.filling.1, sd E' m = sd E₀' m := fun m hm => by
    rw [a3' m hm]; simp only [ringRoot, ite_true, Nat.add_zero]; rw [Nat.mod_eq_of_lt (by omega)]
  rw [← a2] at p
  rw [← a2'] at p'
  refine ⟨_, face_par gC gC' gE gE' hf hb hT bE bE' h h' a1 a1' (by omega) (by omega) (fun m hm s s' h1 h2 => ?_) ?_ ?_⟩
  · exact ⟨m, m, by omega, by omega, (a4 m (by omega)).trans h1, (a4' m (by omega)).trans h2, .inl ⟨rfl, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inl ⟨sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩
    · have g0 : 0 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have b1 := o (i-1) (by omega)
      have b2 := o' (i'-1) (by omega)
      rw [show i - 1 + 1 = i by omega, h1] at b1
      rw [show i' - 1 + 1 = i' by omega, h2] at b2
      refine .inr ⟨_, _, by omega, by omega, (a4 _ (by omega)).trans b1.symm, (a4' _ (by omega)).trans b2.symm, ?_⟩
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j, by omega⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rw [a4 i hi] at h1
    rw [a4' i' hi'] at h2
    rcases Nat.lt_or_ge (i + 1) k with g | g
    · obtain rfl : i = i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inr ⟨i, g, h1, h2⟩
    · have g' : k ≤ i' + 1 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have b1 := o (i + 1 - k) (by omega)
      have b2 := o' (i' + 1 - k) (by omega)
      rw [show k - 1 + (i + 1 - k) = i by omega, h1] at b1
      rw [show k - 1 + (i' + 1 - k) = i' by omega, h2] at b2
      refine .inl ⟨_, _, by omega, by omega, b1, b2, ?_⟩
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j, by omega⟩

theorem right_ring_par (gC : DiskGeometry C) (gC' : DiskGeometry C') (gE : DiskGeometry E₀) (gE' : DiskGeometry E₀')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (hT : T.blue = T'.blue) (bE : E₀.blue = T.blue) (bE' : E₀'.blue = T'.blue)
    (h : FaceAt T C E₀ k w rt lk) (h' : FaceAt T' C' E₀' k w rt' lk')
    (hr : EmbeddedReroot E₀ E (ringRoot .right k E.filling.1)) (hr' : EmbeddedReroot E₀' E' (ringRoot .right k E'.filling.1))
    (u : l + r < T.filling.1) (u' : l + r < T'.filling.1) (e1 : l₁ = l) (e2 : r₁ + 2 = r + k) :
    ∃ R, Par T E T' E' l r l₁ r₁ R := by
  have hk := h.one
  have p := h.per
  have p' := h'.per
  obtain ⟨a1, a2, -, -⟩ := reroot_sd hr
  obtain ⟨a1', a2', -, -⟩ := reroot_sd hr'
  have o := h.outer
  have o' := h'.outer
  rw [← a2] at p
  rw [← a2'] at p'
  -- the slot of the next polygon which is slot `j` of the ring disk
  have back : ∀ {n : ℕ+} {M : ST1.Decorated n} {E₀ E : EmbeddedDisk M}, EmbeddedReroot E₀ E (ringRoot .right k E.filling.1) → k ≤ E.filling.1 + 1 →
      ∀ i j, i < E.filling.1 → (j + 2 = i + k ∧ j < E.filling.1 ∨ j + E.filling.1 + 2 = i + k ∨ i = 0 ∧ k = 1 ∧ j + 1 = E.filling.1) → sd E i = sd E₀ j := by
    intro n M E₀ E hr hq i j hi h
    obtain ⟨j', h1, h2⟩ := right_ring_sd hk hr hi
    rw [h1]; congr 1; omega
  have b := back hr (by omega)
  have b' := back hr' (by omega)
  refine ⟨_, face_par gC gC' gE gE' hf hb hT bE bE' h h' a1 a1' (by omega) (by omega) (fun m hm s s' h1 h2 => ?_) ?_ ?_⟩
  · by_cases g : m + 2 = k
    · exact ⟨0, 0, by omega, by omega, (b 0 m (by omega) (by omega)).trans h1, (b' 0 m (by omega) (by omega)).trans h2, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨E.filling.1 + m + 2 - k, E'.filling.1 + m + 2 - k, by omega, by omega, (b _ m (by omega) (by omega)).trans h1,
        (b' _ m (by omega) (by omega)).trans h2, .inr ⟨k - 2 - m, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inl ⟨sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩
    · have g0 : 0 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have b1 := o (i-1) (by omega)
      have b2 := o' (i'-1) (by omega)
      rw [show i - 1 + 1 = i by omega, h1] at b1
      rw [show i' - 1 + 1 = i' by omega, h2] at b2
      right
      rcases h3 with ⟨rfl, h3⟩ | ⟨j, h3⟩
      · exact ⟨i, i, by omega, by omega, (b i _ (by omega) (by omega)).trans b1.symm, (b' i _ (by omega) (by omega)).trans b2.symm,
          .inl ⟨rfl, by omega⟩⟩
      · by_cases g : j + k = 2
        · exact ⟨0, 0, by omega, by omega, (b 0 _ (by omega) (by omega)).trans b1.symm, (b' 0 _ (by omega) (by omega)).trans b2.symm,
            .inl ⟨rfl, by omega⟩⟩
        · exact ⟨i, i', by omega, by omega, (b i _ (by omega) (by omega)).trans b1.symm, (b' i' _ (by omega) (by omega)).trans b2.symm,
            .inr ⟨j + k - 2, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    obtain ⟨m, c1, c2⟩ := right_ring_sd hk hr hi
    obtain ⟨m', c1', c2'⟩ := right_ring_sd hk hr' hi'
    rw [h1] at c1
    rw [h2] at c1'
    rcases Nat.lt_or_ge (m + 1) k with g | g
    · obtain rfl : m = m' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inr ⟨m, g, c1.symm, c1'.symm⟩
    · have g' : k ≤ m' + 1 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have b1 := o (m + 1 - k) (by omega)
      have b2 := o' (m' + 1 - k) (by omega)
      rw [show k - 1 + (m + 1 - k) = m by omega, ← c1] at b1
      rw [show k - 1 + (m' + 1 - k) = m' by omega, ← c1'] at b2
      refine .inl ⟨_, _, by omega, by omega, b1, b2, ?_⟩
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inr ⟨1, by rcases h3 with h3 | ⟨j, h3⟩ <;> omega⟩
      · rcases h3 with h3 | ⟨j, h3⟩
        · exact .inl (by omega)
        · exact .inr ⟨j + 2 - k, by omega⟩

end Face

/-- **One step in two maps.** -/
theorem step_par {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {g : F14.Step} {l r l₁ r₁ : ℕ}
    (hT : DiskGeometry T) (hT' : DiskGeometry T') (h : EmbeddedStep T g C E) (h' : EmbeddedStep T' g C' E')
    (hf : C.filling = C'.filling) (hb : T.blue = T'.blue) (u : l + r < T.filling.1) (u' : l + r < T'.filling.1)
    (e1 : (l₁ : ℤ) = l + if g.side = .left then g.increment else 0) (e2 : (r₁ : ℤ) = r + if g.side = .right then g.increment else 0) :
    (∃ R, Par T E T' E' l r l₁ r₁ R) ∧ E.blue = T.blue ∧ E'.blue = T'.blue := by
  have gC := (step_facts hT h).1.gC
  have gC' := (step_facts hT' h').1.gC
  rcases g with ⟨_ | _, j⟩ | ⟨s, runs⟩
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨-, h'⟩ := h'
    simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
    obtain ⟨rt, h1⟩ := bridge_at hT h
    obtain ⟨rt', h1'⟩ := bridge_at hT' h'
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, b1', b2', -⟩ := h'
    exact ⟨left_par gC gC' hf (b1.trans (hb.trans b1'.symm)) h1 h1' u u' (by omega) (by omega), b2, b2'⟩
  · obtain ⟨rfl, D, hr, h⟩ := h
    obtain ⟨-, D', hr', h'⟩ := h'
    simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
    obtain ⟨rt, h1⟩ := bridge_at hT h
    obtain ⟨rt', h1'⟩ := bridge_at hT' h'
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, b1', b2', -⟩ := h'
    exact ⟨right_par gC gC' hf (b2.trans (hb.trans b2'.symm)) h1 h1' hr hr' u u' (by omega) (by omega),
      hr.2.2.1.trans b1, hr'.2.2.1.trans b1'⟩
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨D', hr', h'⟩ := h'
    have gE := (face_cut hT h).1.gE
    have gE' := (face_cut hT' h').1.gE
    obtain ⟨rt, lk, h1⟩ := face_at hT h
    obtain ⟨rt', lk', h1'⟩ := face_at hT' h'
    have hk := h.1
    obtain ⟨-, -, -, -, -, -, -, b1, b2, -⟩ := h
    obtain ⟨-, -, -, -, -, -, -, b1', b2', -⟩ := h'
    have hb' : C.blue = C'.blue := by rw [b1, b1', hb]
    refine ⟨?_, hr.2.2.1.trans b2, hr'.2.2.1.trans b2'⟩
    cases s
    · simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
      exact left_ring_par gC gC' gE gE' hf hb' hb b2 b2' h1 h1' hr hr' u u' (by omega) (by omega)
    · simp only [F14.Step.side, F14.Step.increment, ite_true, reduceCtorEq, ite_false, add_zero] at e1 e2
      exact right_ring_par gC gC' gE gE' hf hb' hb b2 b2' h1 h1' hr hr' u u' (by omega) (by omega)

end CriticalFK.P1492
