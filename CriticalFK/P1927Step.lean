import CriticalFK.P1492Ring

/-! P1927: `P1492.step_par` with the relation written out (its proof is the one of P1492): sides of the child,
the active edge, links. So the relation can be compared with the names of the flags. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P1487 P1492

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

section Bridge
variable {T C E : EmbeddedDisk M} {T' C' E' : EmbeddedDisk M'} {l r l₁ r₁ : ℕ}

theorem left_par {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} (gC : DiskGeometry C) (gC' : DiskGeometry C')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (h : BridgeAt T C E rt) (h' : BridgeAt T' C' E' rt')
    (w : l + r < T.filling.1) (w' : l + r < T'.filling.1) (e1 : l₁ + C.filling.1 + 2 = l) (e2 : r₁ = r) :
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' (Empty.elim : Empty → TutteSide M) Empty.elim) := by
  have hd : C'.filling.1 = C.filling.1 := by rw [hf]
  have p := h.per
  have p' := h'.per
  have mid' := h'.mid
  have left' := h'.left
  have right' := h'.right
  rw [hd] at p' mid' left' right'
  refine bridge_par gC gC' hf hb h.root h'.root h.rtD h'.rtD h.rtE h'.rtE h.disj h'.disj h.cover h'.cover h.subD h'.subD
    h.subE h'.subE (fun m hm s s' h1 h2 => ?_) (fun b => ?_) ?_ ?_
  · exact ⟨m+1, m+1, by omega, by omega, (h.left m hm).trans h1, (left' m hm).trans h2, .inl ⟨rfl, by omega⟩⟩
  · cases b
    · exact ⟨0, 0, by omega, by omega, h.root.zero, h'.root.zero, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, _, by omega, by omega, h.mid, mid', .inl ⟨rfl, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.lt_or_ge i (C.filling.1 + 2) with g | g
    · obtain rfl : i = i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact .inr (.inl ⟨false, sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩)
      · rcases Nat.lt_or_ge i (C.filling.1 + 1) with g1 | g1
        · have a1 := h.left (i-1) (by omega)
          have a2 := left' (i-1) (by omega)
          rw [show i - 1 + 1 = i by omega] at a1 a2
          exact .inl ⟨i-1, by omega, a1.symm.trans h1, a2.symm.trans h2⟩
        · obtain rfl : i = C.filling.1 + 1 := by omega
          exact .inr (.inl ⟨true, sd_eq h1 h.mid, sd_eq h2 mid'⟩)
    · have g' : C.filling.1 + 2 ≤ i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have a1 := h.right (i-(C.filling.1+2)) (by omega)
      have a2 := right' (i'-(C.filling.1+2)) (by omega)
      rw [show C.filling.1 + 2 + (i-(C.filling.1+2)) = i by omega] at a1
      rw [show C.filling.1 + 2 + (i'-(C.filling.1+2)) = i' by omega] at a2
      refine .inr (.inr ⟨_, _, by omega, by omega, a1.symm.trans h1, a2.symm.trans h2, ?_⟩)
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j, by omega⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    refine ⟨_, _, by omega, by omega, (h.right i hi).trans h1, (right' i' hi').trans h2, ?_⟩
    rcases h3 with h3 | ⟨j, h3⟩
    · exact .inl (by omega)
    · exact .inr ⟨j, by omega⟩

theorem right_par {E₀ : EmbeddedDisk M} {E₀' : EmbeddedDisk M'} {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'}
    (gC : DiskGeometry C) (gC' : DiskGeometry C')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (h : BridgeAt T E₀ C rt) (h' : BridgeAt T' E₀' C' rt')
    (hr : EmbeddedReroot E₀ E (E.filling.1 - 1)) (hr' : EmbeddedReroot E₀' E' (E'.filling.1 - 1))
    (w : l + r < T.filling.1) (w' : l + r < T'.filling.1) (e1 : l₁ = l) (e2 : r₁ + C.filling.1 + 2 = r) :
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' (Empty.elim : Empty → TutteSide M) Empty.elim) := by
  have hd : C'.filling.1 = C.filling.1 := by rw [hf]
  have p := h.per
  have p' := h'.per
  have mid := h.mid
  have mid' := h'.mid
  have left := h.left
  have left' := h'.left
  have right := h.right
  have right' := h'.right
  obtain ⟨a1, a2, -, a3⟩ := reroot_sd hr
  obtain ⟨a1', a2', -, a3'⟩ := reroot_sd hr'
  rw [hd] at p' right'
  rw [← a2] at p mid left right a3
  rw [← a2'] at p' mid' left' right' a3'
  have key : ∀ {n : ℕ+} {M : ST1.Decorated n} {T E E₀ : EmbeddedDisk M}, (∀ m < E.filling.1, sd E m = sd E₀ ((m + (E.filling.1 - 1)) % E.filling.1)) →
      (∀ m < E.filling.1, sd T (m + 1) = sd E₀ m) → ∀ m < E.filling.1, sd E m = sd T (if m = 0 then E.filling.1 else m) := by
    intro n M T E E₀ h1 h2 m hm
    rw [h1 m hm]
    split_ifs with h0
    · subst h0
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega), ← h2 _ (by omega)]
      congr 1; omega
    · rw [show m + (E.filling.1 - 1) = (m - 1) + E.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), ← h2 _ (by omega)]
      congr 1; omega
  have k := key a3 left
  have k' := key a3' left'
  refine bridge_par gC gC' hf hb h.root h'.root h.rtE h'.rtE (by rw [a1]; exact h.rtD) (by rw [a1']; exact h'.rtD)
    (by rw [a1]; exact h.disj.symm) (by rw [a1']; exact h'.disj.symm)
    (fun a => by rw [a1]; exact (h.cover a).elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr)
    (fun a => by rw [a1']; exact (h'.cover a).elim (fun h => .inr (.inl h)) fun h => h.imp_right .inr) h.subE h'.subE
    (by rw [a1]; exact h.subD) (by rw [a1']; exact h'.subD) (fun m hm s s' h1 h2 => ?_) (fun b => ?_) ?_ ?_
  · exact ⟨_, _, by omega, by omega, (right m hm).trans h1, (right' m hm).trans h2, .inr ⟨C.filling.1 - m, by omega⟩⟩
  · cases b
    · exact ⟨0, 0, by omega, by omega, h.root.zero, h'.root.zero, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨_, _, by omega, by omega, mid, mid', .inr ⟨C.filling.1 + 1, by omega⟩⟩
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      exact .inr (.inl ⟨false, sd_eq h1 h.root.zero, sd_eq h2 h'.root.zero⟩)
    rcases Nat.lt_or_ge E.filling.1 i with g | g
    · have g' : E'.filling.1 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      obtain ⟨j, -, -, h3, h3'⟩ : ∃ j, 1 ≤ j ∧ j ≤ r ∧ i + j = T.filling.1 ∧ i' + j = T'.filling.1 := by
        rcases h3 with h3 | h3
        · omega
        · exact h3
      rcases Nat.lt_or_ge i (E.filling.1 + 2) with g1 | g1
      · obtain rfl : i = E.filling.1 + 1 := by omega
        obtain rfl : i' = E'.filling.1 + 1 := by omega
        exact .inr (.inl ⟨true, sd_eq h1 mid, sd_eq h2 mid'⟩)
      · have b1 := right (i-(E.filling.1+2)) (by omega)
        have b2 := right' (i'-(E'.filling.1+2)) (by omega)
        rw [show E.filling.1 + 2 + (i-(E.filling.1+2)) = i by omega] at b1
        rw [show E'.filling.1 + 2 + (i'-(E'.filling.1+2)) = i' by omega,
          show i'-(E'.filling.1+2) = i-(E.filling.1+2) by omega] at b2
        exact .inl ⟨_, by omega, b1.symm.trans h1, b2.symm.trans h2⟩
    · have g' : i' ≤ E'.filling.1 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      have g0 : 0 < i' := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      by_cases c : ∃ j, 1 ≤ j ∧ j ≤ r ∧ i + j = T.filling.1 ∧ i' + j = T'.filling.1
      · obtain ⟨j, c1, c2, c3, c4⟩ := c
        by_cases c5 : i = E.filling.1
        · refine .inr (.inr ⟨0, 0, by omega, by omega, ?_, ?_, .inl ⟨rfl, by omega⟩⟩)
          · rw [k 0 (by omega), ite_eq_left rfl, ← c5]; exact h1
          · rw [k' 0 (by omega), ite_eq_left rfl, show E'.filling.1 = i' by omega]; exact h2
        · refine .inr (.inr ⟨i, i', by omega, by omega, ?_, ?_, .inr ⟨j - (C.filling.1 + 2), by omega⟩⟩)
          · rw [k i (by omega), ite_eq_right (by omega)]; exact h1
          · rw [k' i' (by omega), ite_eq_right (by omega)]; exact h2
      · rcases h3 with ⟨rfl, h3⟩ | h3
        · refine .inr (.inr ⟨i, i, by omega, by omega, ?_, ?_, .inl ⟨rfl, by omega⟩⟩)
          · rw [k i (by omega), ite_eq_right (by omega)]; exact h1
          · rw [k' i (by omega), ite_eq_right (by omega)]; exact h2
        · exact (c h3).elim
  · rintro s s' ⟨i, i', hi, hi', h1, h2, h3⟩
    rw [k i hi] at h1
    rw [k' i' hi'] at h2
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · obtain rfl : i' = 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rw [ite_eq_left rfl] at h1 h2
      exact ⟨_, _, by omega, by omega, h1, h2, .inr ⟨C.filling.1 + 2, by omega⟩⟩
    · have g0 : i' ≠ 0 := by rcases h3 with h3 | ⟨j, h3⟩ <;> omega
      rw [ite_eq_right (by omega)] at h1 h2
      refine ⟨_, _, by omega, by omega, h1, h2, ?_⟩
      rcases h3 with h3 | ⟨j, h3⟩
      · exact .inl (by omega)
      · exact .inr ⟨j + (C.filling.1 + 2), by omega⟩

end Bridge

section Face
variable {T C E E₀ : EmbeddedDisk M} {T' C' E' E₀' : EmbeddedDisk M'} {l r l₁ r₁ k : ℕ} {w : List Bool}
  {rt : Bool → TutteSide M} {rt' : Bool → TutteSide M'} {lk : Fin w.length × Bool → TutteSide M} {lk' : Fin w.length × Bool → TutteSide M'}

theorem left_ring_par (gC : DiskGeometry C) (gC' : DiskGeometry C') (gE : DiskGeometry E₀) (gE' : DiskGeometry E₀')
    (hf : C.filling = C'.filling) (hb : C.blue = C'.blue) (hT : T.blue = T'.blue) (bE : E₀.blue = T.blue) (bE' : E₀'.blue = T'.blue)
    (h : FaceAt T C E₀ k w rt lk) (h' : FaceAt T' C' E₀' k w rt' lk')
    (hr : EmbeddedReroot E₀ E (ringRoot .left k E.filling.1)) (hr' : EmbeddedReroot E₀' E' (ringRoot .left k E'.filling.1))
    (u : l + r < T.filling.1) (u' : l + r < T'.filling.1) (e1 : l₁ + 2 = l + k) (e2 : r₁ = r) :
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' lk lk') := by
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
  refine face_par gC gC' gE gE' hf hb hT bE bE' h h' a1 a1' (by omega) (by omega) (fun m hm s s' h1 h2 => ?_) ?_ ?_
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
    Par T E T' E' l r l₁ r₁ (SR C C' rt rt' lk lk') := by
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
  refine face_par gC gC' gE gE' hf hb hT bE bE' h h' a1 a1' (by omega) (by omega) (fun m hm s s' h1 h2 => ?_) ?_ ?_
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

end CriticalFK.P1927
