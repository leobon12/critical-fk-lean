import CriticalFK.P1931Rim

/-! P1931: the helper before its block. What is behind the slots of the helper polygon at time `helperInner`: an omitted near
triangle, or a slot of the rim of the disk in use, compared through the anchors. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

theorem helper_near {W : Stage M} {e : PassageCase} {r P : ℝ} {y : ℕ} (hy : y < helperInner e r) : W.inner.exposed y ∪ (W.inner.child y).cell ⊆ W.near e r P :=
  union_subset (fun _ hx => .inl (.inr (.inl (mem_iUnion₂.2 ⟨y, hy, hx⟩)))) fun _ hx => .inl (.inr (.inr (mem_iUnion₂.2 ⟨y, hy, hx⟩)))

/-- Slots of the helper polygon at time `helperInner` near its two ends. -/
theorem helper_band {W : Stage M} {e : PassageCase} {r P : ℝ} {N F κ d Λ : ℤ} (hs : Sizes e r P N F κ d Λ) (h1 : 1 ≤ helperInner e r) (h0 : W.run.height 0 = 0)
    {j : ℕ} (hj : j < (W.inner.state (helperInner e r)).filling.1) {s} (hsd : sd (W.inner.state (helperInner e r)) j = some s)
    (h : j = 0 ∨ |W.run.height (helperInner e r) - j| ≤ 2*N - 2 ∨ |W.run.height (helperInner e r) - j - W.run.floor 0| ≤ 2*N - 2) : tutteSideTrace M s ⊆ W.near e r P := by
  rw [← sd_trace hsd]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · refine Subset.trans ?_ (helper_near (y := helperInner e r - 1) (by omega))
    have : helperInner e r - 1 + 1 = helperInner e r := by omega
    intro x hx
    refine .inl (.inr ?_)
    rw [this]; exact hx
  · intro x hx
    refine .inr (.inr (mem_iUnion₂.2 ⟨j, ⟨hj0, hj, .inl ?_⟩, hx⟩))
    change _ ∨ _
    have c1 : (((W.run.height (helperInner e r) - j - W.run.height ((0:ℕ):ℤ).toNat : ℤ) : ℝ)) = ((W.run.height (helperInner e r) - j : ℤ) : ℝ) := by
      simp [h0]
    rcases h with h | h | h
    · omega
    · left
      have := hs.near _ h
      push_cast at this c1 ⊢
      simpa [Stage.inner, drawTrace, h0] using this
    · right
      have := hs.near _ h
      push_cast at this ⊢
      simpa [Stage.inner, drawTrace] using this

section Two
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (hs : Sizes e r P N F κ d Λ)
  (hk : W.Ok e r P) (hk' : W'.Ok e r P) (H : Rim W W' e r P c δ₀ δ₁ δ₀' δ₁') (hc : 3 * c ≤ 3 * F - N ∧ 3 * F - N ≤ 3 * c + 2)
  (O : HOne W e r P N F κ d Λ) (O' : HOne W' e r P N F κ d Λ) (T : HTwo W W' e r P N Λ δ₀ δ₁ δ₀' δ₁') (hb : Big e r P)
  (hd : Disjoint (W.near e r P) (W.far e r P))

local notation "VV" => V (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P)
local notation "NearC" => Cls (W.near e r P) (RelS W W' e r P) (W'.Gap e r P)
local notation "FarC" => Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P)

/-- The displacement of the anchors. -/
theorem anchors_near (hs : Sizes e r P N F κ d Λ) (O : HOne W e r P N F κ d Λ) (O' : HOne W' e r P N F κ d Λ) (T : HTwo W W' e r P N Λ δ₀ δ₁ δ₀' δ₁') :
    |δ₀ - δ₀'| ≤ 2*κ + 2*d ∧ |δ₁' - δ₁| ≤ 2*κ + 2*d ∧ |δ₀ - N| ≤ κ + d + N/200 + 1 ∧ |δ₁ - N| ≤ κ + d + N/200 + 1 ∧
      |δ₀' - N| ≤ κ + d + N/200 + 1 ∧ |δ₁' - N| ≤ κ + d + N/200 + 1 := by
  have a := T.left
  have b := T.right
  have c1 := T.small₀
  have c2 := T.small₁
  have p1 := O.osc _ le_rfl
  have p2 := O'.osc _ le_rfl
  have p3 := O.off
  have p4 := O'.off
  have f0 := O.f0
  have f0' := O'.f0
  have h1 := hs.N0
  simp only [abs_le] at p1 p2 p3 p4 ⊢
  have c1' := abs_le.1 (show |W.run.height (helperInner e r) + W.offset + δ₀ - N| ≤ N/200 by omega)
  have c2' := abs_le.1 (show |W.run.floor (helperInner e r) + W.poly.filling.1 - 1 + W.offset - δ₁ + N| ≤ N/200 by omega)
  omega

include hs hk hk' H hc O O' T hb hd

omit hk' hc hb in
theorem used_near {k' : ℤ} (h1 : 4 * |k'| ≤ 3 * N) (hcF : |k'| < c) {s'} (h : P1488.slotAt W'.used (W'.slot + k') = some s') : NearC s' := by
  have a := anchors_near hs O O' T
  have h2 := hs.N0
  have h3 := hs.κN
  have h4 := hs.dN
  have hq : 0 < W.used.filling.1 := used_pos hs hk (by have := O.wide; have := hs.Λ0; have := hs.far; omega)
  simp only [abs_le] at a
  have h5 := abs_le.1 (show |k'| ≤ 3*N/4 by omega)
  rcases le_total 0 k' with h0 | h0
  · obtain ⟨s, hsd⟩ := slotAt_some (T := W.used) hq (W.slot + (k' + δ₀ - δ₀'))
    exact (H.left k' h0 (by rwa [abs_of_nonneg h0] at hcF) s s' hsd h).toNear hd (near_arc hs hq (by rw [abs_le]; omega) hsd)
  · obtain ⟨s, hsd⟩ := slotAt_some (T := W.used) hq (W.slot + (k' + δ₁' - δ₁))
    exact (H.right k' h0 (by rw [abs_of_nonpos h0] at hcF; omega) s s' hsd h).toNear hd (near_arc hs hq (by rw [abs_le]; omega) hsd)

omit hb in
theorem poly_near {i : ℕ} (hi : i < W'.poly.filling.1) {s'} (h : sd W'.poly i = some s')
    (h1 : 4 * |(i:ℤ) - W'.offset| ≤ 3 * N ∨ 4 * |(i:ℤ) - W'.offset - W'.poly.filling.1| ≤ 3 * N) : NearC s' := by
  have h2 := hs.N0
  have h3 := hs.far
  rcases h1 with h1 | h1
  · refine used_near hs hk H O O' T hd h1 (by omega) ?_
    rw [intact hs hk' hi (m := 0) (by ring) (by omega)]; exact h
  · refine used_near hs hk H O O' T hd h1 (by omega) ?_
    rw [intact hs hk' hi (m := -1) (by ring) (by omega)]; exact h

/-- A slot at a time before the block which was touched, or is close to the ends, is near. -/
theorem touched {x : ℕ} (hx : x ≤ helperInner e r) {j : ℕ} (hj : j < (W'.inner.state x).filling.1) {s'} (h : sd (W'.inner.state x) j = some s')
    (h1 : -3 * κ - 1 ≤ W'.run.height x - j ∨ W'.run.height x - j ≤ W'.run.floor 0 + 3 * κ + 1) : NearC s' := by
  have w := innerW hk'
  have hl := O'.long
  have hl2 := O'.le
  have a := O'.osc x hx
  have f0 := O'.f0
  have h0 := O'.h0
  have o := O'.off
  have b1 := hs.N0
  have b2 := hs.κN
  have b3 := hs.dN
  have b4 := hs.dκ
  have b5 := hs.Λ0
  have b6 := hs.far
  have wd := O'.wide
  simp only [abs_le] at a o
  rcases w.prov (Nat.zero_le x) (by omega) hj h with ⟨y, -, h3, t, h4, h5⟩ | ⟨i, h3, h4, h5⟩
  · exact .inl ⟨t, h4, inner_gap hk' hb (by omega) h5⟩
  · rw [inner0 hk'] at h3 h4
    refine poly_near hs hk hk' H hc O O' T hd h3 h4 ?_
    have e : W'.run.height x - j = -i ∨ -(i:ℤ) = W'.run.height x ∧ j = 0 ∨ -(i:ℤ) = W'.run.floor x - 1 := by
      rcases h5 with ⟨rfl, rfl⟩ | ⟨-, -, h6, h7⟩
      · left; omega
      · rcases Nat.eq_zero_or_pos j with rfl | h8
        · have := h7 rfl; omega
        · have := h6 h8; omega
    rcases abs_cases ((i:ℤ) - W'.offset) with g | g <;> rcases abs_cases ((i:ℤ) - W'.offset - W'.poly.filling.1) with g' | g' <;> omega

omit hs hk hk' H hc O O' T hb hd in
/-- The other slots at time `helperInner` are old. -/
theorem untouched {n : ℕ+} {M : ST1.Decorated n} {W : Stage M} (hk : W.Ok e r P) (O : HOne W e r P N F κ d Λ) {j : ℕ} {s}
    (h : sd (W.inner.state (helperInner e r)) j = some s)
    (h1 : W.run.height (helperInner e r) - j < -κ) (h2 : W.run.floor 0 + κ ≤ W.run.height (helperInner e r) - j) :
    ∃ i < W.poly.filling.1, sd W.poly i = some s ∧ (i:ℤ) = -(W.run.height (helperInner e r) - j) := by
  have w := innerW hk
  have hl := O.long
  have hl2 := O.le
  have h0 := O.h0
  have f0 := O.f0
  have p := w.persist (u := 0) (v := helperInner e r) (Nat.zero_le _) (by omega) (L := W.run.height (helperInner e r) - j) fun x _ h3 => by
    have := O.osc x h3
    simp only [abs_le] at this; omega
  have a := (O.osc 0 (Nat.zero_le _)).1
  have b := abs_nonneg (W.run.height 0)
  rw [show (W.run.height (helperInner e r) - (W.run.height (helperInner e r) - j)).toNat = j by omega, h, inner0 hk] at p
  exact ⟨_, by omega, p.symm, by omega⟩

omit hk' H hc O O' T hb hd in
/-- A slot of the first polygon as a slot of the disk in use. -/
theorem old_slot (hw : W.Whole) {i : ℕ} (hi : i < W.poly.filling.1) {s} (h : sd W.poly i = some s) {k m : ℤ} (h5 : W.offset + k = i + W.poly.filling.1 * m) :
    P1488.slotAt W.used (W.slot + k) = some s ∧ W.used.filling.1 = W.poly.filling.1 := by
  refine ⟨by rw [← hw.2.2 k, slotAt_mk hi h5]; exact h, whole_per hk hw (by omega) (used_pos hs hk (by omega))⟩

/-- What is behind the slots at the first time of the block, on the left. -/
theorem start_left {j j' : ℕ} (hj : j < (W.inner.state (helperInner e r)).filling.1) (hj' : j' < (W'.inner.state (helperInner e r)).filling.1) {s s'}
    (h1 : sd (W.inner.state (helperInner e r)) j = some s) (h2 : sd (W'.inner.state (helperInner e r)) j' = some s')
    (h3 : (j:ℤ) ≤ Λ) (h4 : (j':ℤ) = j) (hw : W.Whole) : VV s s' := by
  have an := (anchors_near hs O O' T).1
  have tl := T.left
  have a := (O.osc _ le_rfl).1
  have a' := (O'.osc _ le_rfl).1
  have f0 := O.f0
  have f0' := O'.f0
  have o := O.off
  have o' := O'.off
  have b1 := hs.N0
  have b2 := hs.κN
  have b3 := hs.dN
  have b4 := hs.dκ
  have b5 := hs.Λ0
  have b6 := hs.far
  have wd := O.wide
  have wd' := O'.wide
  have band := fun h => helper_band hs O.one O.h0 hj h1 (P := P) (.inr (.inl h))
  have tch := fun h => touched hs hk hk' H hc O O' T hb hd le_rfl hj' h2 (.inl h)
  have un := untouched hk O h1
  have un' := untouched hk' O' h2
  have pf := fun i hi e => poly_far (j := i) (s' := s') hs hk' H (by omega) hb hi e
  clear hb hd T O O'
  simp only [abs_le] at a a' o o' an band
  generalize W.run.height (helperInner e r) = A at *
  generalize W'.run.height (helperInner e r) = A' at *
  generalize W.run.floor 0 = B at *
  generalize W'.run.floor 0 = B' at *
  by_cases g : -κ ≤ A' - j' ∨ -κ ≤ A - j
  · exact .inr (.inl ⟨band (by omega), tch (by omega)⟩)
  obtain ⟨i, hi, e1, e2⟩ := un (by omega) (by omega)
  obtain ⟨i', hi', e1', e2'⟩ := un' (by omega) (by omega)
  obtain ⟨k1, hpq⟩ := old_slot hs hk hw hi e1 (k := i - W.offset) (m := 0) (by ring)
  clear un un' band tch
  by_cases g3 : i' - W'.offset < c
  · refine H.left (i' - W'.offset) (by omega) g3 s s' ?_ ?_
    · rw [show (i':ℤ) - W'.offset + δ₀ - δ₀' = i - W.offset by omega]; exact k1
    · rw [intact hs hk' hi' (m := 0) (by ring) (by rw [abs_le]; omega)]; exact e1'
  · exact .inr (.inr ⟨far_arc hs (by omega) (by omega) k1, pf i' hi' e1' (by omega) (by omega)⟩)

/-- The same on the right. -/
theorem start_right {j j' : ℕ} (hj : j < (W.inner.state (helperInner e r)).filling.1) (hj' : j' < (W'.inner.state (helperInner e r)).filling.1) {s s'}
    (h1 : sd (W.inner.state (helperInner e r)) j = some s) (h2 : sd (W'.inner.state (helperInner e r)) j' = some s')
    (h3 : W.run.height (helperInner e r) - j < W.run.floor (helperInner e r) + Λ)
    (h4 : W'.run.height (helperInner e r) - j' - W'.run.floor (helperInner e r) = W.run.height (helperInner e r) - j - W.run.floor (helperInner e r)) (hw : W.Whole) : VV s s' := by
  have an := (anchors_near hs O O' T).2.1
  have tr := T.right
  have a := (O.osc _ le_rfl).2
  have a' := (O'.osc _ le_rfl).2
  have f0 := O.f0
  have f0' := O'.f0
  have o := O.off
  have o' := O'.off
  have b1 := hs.N0
  have b2 := hs.κN
  have b3 := hs.dN
  have b4 := hs.dκ
  have b5 := hs.Λ0
  have b6 := hs.far
  have wd := O.wide
  have wd' := O'.wide
  have q := (innerW hk).per (helperInner e r) (by have := O.long; have := O.le; omega)
  have band := fun h => helper_band hs O.one O.h0 hj h1 (P := P) (.inr (.inr h))
  have tch := fun h => touched hs hk hk' H hc O O' T hb hd le_rfl hj' h2 (.inr h)
  have un := untouched hk O h1
  have un' := untouched hk' O' h2
  have pf := fun i hi e => poly_far (j := i) (s' := s') hs hk' H (by omega) hb hi e
  clear hb hd T O O'
  simp only [abs_le] at a a' o o' an band
  generalize W.run.height (helperInner e r) = A at *
  generalize W'.run.height (helperInner e r) = A' at *
  generalize W.run.floor (helperInner e r) = E at *
  generalize W'.run.floor (helperInner e r) = E' at *
  generalize W.run.floor 0 = B at *
  generalize W'.run.floor 0 = B' at *
  by_cases g : A' - j' < B' + κ ∨ A - j < B + κ
  · exact .inr (.inl ⟨band (by omega), tch (by omega)⟩)
  obtain ⟨i, hi, e1, e2⟩ := un (by omega) (by omega)
  obtain ⟨i', hi', e1', e2'⟩ := un' (by omega) (by omega)
  obtain ⟨k1, hpq⟩ := old_slot hs hk hw hi e1 (k := i - W.offset) (m := 0) (by ring)
  have k2 := (old_slot hs hk hw hi e1 (k := i - W.offset - W.poly.filling.1) (m := -1) (by ring)).1
  clear un un' band tch
  by_cases g3 : -c < i' - W'.offset - W'.poly.filling.1
  · refine H.right (i' - W'.offset - W'.poly.filling.1) (by omega) g3 s s' ?_ ?_
    · rw [show (i':ℤ) - W'.offset - W'.poly.filling.1 + δ₁' - δ₁ = i - W.offset - W.poly.filling.1 by omega]; exact k2
    · rw [intact hs hk' hi' (m := -1) (by ring) (by rw [abs_le]; omega)]; exact e1'
  · exact .inr (.inr ⟨far_arc hs (by omega) (by omega) k1, pf i' hi' e1' (by omega) (by omega)⟩)

/-- What is behind the slots at the first time of the block. -/
theorem start (hw : W.Whole) {L : ℤ} {s s'} (hl : LP W.inner.state W.run.height W'.inner.state W'.run.height (W.run.height (helperInner e r) - Λ) (W'.run.height (helperInner e r) - Λ)
    (W.run.floor (helperInner e r) + Λ) (W'.run.floor (helperInner e r) + Λ) (helperInner e r) (helperInner e r) L s s') : VV s s' := by
  obtain ⟨j, j', hj, hj', h1, h2, rfl, h3 | h3⟩ := hl
  · exact start_left hs hk hk' H hc O O' T hb hd hj hj' h1 h2 (by omega) (by omega) hw
  · exact start_right hs hk hk' H hc O O' T hb hd hj hj' h1 h2 h3.1 (by omega) hw

omit hk O T hd in
theorem start_mid {j : ℕ} {s'} (h : sd (W'.inner.state (helperInner e r)) j = some s')
    (h1 : W'.run.floor (helperInner e r) + Λ ≤ W'.run.height (helperInner e r) - j) (h2 : W'.run.height (helperInner e r) - j < W'.run.height (helperInner e r) - Λ) : FarC s' := by
  have a' := O'.osc _ le_rfl
  have f0' := O'.f0
  have o' := O'.off
  have b1 := hs.N0
  have b2 := hs.κN
  have b3 := hs.dN
  have b5 := hs.Λ0
  have b6 := hs.far
  simp only [abs_le] at a' o'
  obtain ⟨i', hi', e1', e2'⟩ := untouched hk' O' h (by omega) (by omega)
  exact poly_far hs hk' H (by omega) hb hi' e1' (by omega) (by omega)
end Two

end CriticalFK.P1931
