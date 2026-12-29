import CriticalFK.P1825Step

/-! P1879, lists: the slots of an old rim R which lie on the boundary of a later disk are one piece (`P1825.Arc`). If two old
slots, before and after t, are on the boundary, then near t both lists are the same. -/
namespace CriticalFK.P1879
open P1825 (Arc)

/-- Where a slot of the piece stands. -/
theorem arc_place {R L : List ℕ} (h : Arc R L) (hR : R.Nodup) (hL : L.Nodup) : ∃ x n b : ℕ,
    (∀ u ∈ R, (u ∈ L ↔ x ≤ R.idxOf u ∧ R.idxOf u < x + b)) ∧ (∀ s ∈ L, (s ∈ R ↔ n ≤ L.idxOf s ∧ L.idxOf s < n + b)) ∧
      ∀ u ∈ R, u ∈ L → R.idxOf u + n = L.idxOf u + x := by
  obtain ⟨X, B, Y, N, M, rfl, rfl, h3, h4⟩ := h
  have place : ∀ {X B Y : List ℕ}, (X ++ B ++ Y).Nodup → ∀ u ∈ X ++ B ++ Y,
      (u ∈ B ↔ X.length ≤ (X ++ B ++ Y).idxOf u ∧ (X ++ B ++ Y).idxOf u < X.length + B.length) ∧
        (u ∈ B → (X ++ B ++ Y).idxOf u = X.length + B.idxOf u) := by
    intro X B Y hn u hu
    rw [List.append_assoc] at hn
    obtain ⟨-, hBY, hd⟩ := List.nodup_append.1 hn
    obtain ⟨-, -, hd'⟩ := List.nodup_append.1 hBY
    rw [List.append_assoc]
    by_cases hX : u ∈ X
    · have hB : u ∉ B := fun hB => hd u hX u (by simp [hB]) rfl
      rw [List.idxOf_append_of_mem hX]
      have := List.idxOf_lt_length_iff.2 hX
      exact ⟨⟨fun h => absurd h hB, fun h => by omega⟩, fun h => absurd h hB⟩
    · rw [List.idxOf_append_of_notMem hX]
      by_cases hB : u ∈ B
      · rw [List.idxOf_append_of_mem hB]
        have := List.idxOf_lt_length_iff.2 hB
        exact ⟨⟨fun _ => by omega, fun _ => hB⟩, fun _ => rfl⟩
      · rw [List.idxOf_append_of_notMem hB]
        exact ⟨⟨fun h => absurd h hB, fun h => by omega⟩, fun h => absurd h hB⟩
  refine ⟨X.length, N.length, B.length, fun u hu => ?_, fun s hs => ?_, fun u hu hu' => ?_⟩
  · rw [← (place hR u hu).1]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    simp only [List.mem_append] at h
    rcases h with (h | h) | h
    exacts [absurd hu (h3 u h), h, absurd hu (h4 u h)]
  · rw [← (place hL s hs).1]
    refine ⟨fun h => ?_, fun h => by simp [h]⟩
    simp only [List.mem_append] at hs
    rcases hs with (hs | hs) | hs
    exacts [absurd h (h3 s hs), hs, absurd h (h4 s hs)]
  · have hB : u ∈ B := by
      simp only [List.mem_append] at hu'
      rcases hu' with (h | h) | h
      exacts [absurd hu (h3 u h), h, absurd hu (h4 u h)]
    rw [(place hR u hu).2 hB, (place hL u hu').2 hB]
    omega

/-- The old rim R and the boundary `bd` are the same near t, up to distance r, and t is far from both ends of `bd`. -/
structure Wide (r : ℝ) (R bd : List ℕ) (t : ℕ) : Prop where
  near : ∀ s ∈ bd, |(bd.idxOf s : ℝ) - bd.idxOf t| ≤ r → s ∈ R ∧ (R.idxOf s : ℝ) - R.idxOf t = (bd.idxOf s : ℝ) - bd.idxOf t
  lo : r ≤ bd.idxOf t
  hi : (bd.idxOf t : ℝ) + r ≤ bd.length
  keep : ∀ u ∈ R, |(R.idxOf u : ℝ) - R.idxOf t| ≤ r → u ∈ bd ∧ 0 < bd.idxOf u

theorem Wide.mono {r r' : ℝ} {R bd : List ℕ} {t : ℕ} (h : Wide r R bd t) (hr : r' ≤ r) : Wide r' R bd t :=
  ⟨fun s hs h1 => h.near s hs (h1.trans hr), hr.trans h.lo, (by linarith [h.hi]), fun u hu h1 => h.keep u hu (h1.trans hr)⟩

/-- Two old slots on the boundary, one before and one after t. -/
theorem wide_of {R L bd : List ℕ} (hR : R.Nodup) (hb : bd.Nodup) (hA : Arc R L) (hbd : bd = L ∨ ∃ a, bd = a :: L) {g g' t : ℕ}
    (hg : g ∈ R) (hg' : g' ∈ R) (ht : t ∈ R) (gL : g ∈ L) (gL' : g' ∈ L) {r : ℝ} (hr : 0 ≤ r) (h1 : (R.idxOf g : ℝ) + r < R.idxOf t)
    (h2 : (R.idxOf t : ℝ) + r < R.idxOf g') : Wide r R bd t ∧ t ∈ L := by
  have hL : L.Nodup := by
    rcases hbd with rfl | ⟨a, rfl⟩
    exacts [hb, (List.nodup_cons.1 hb).2]
  obtain ⟨x, n, b, p1, p2, p3⟩ := arc_place hA hR hL
  obtain ⟨g1, -⟩ := (p1 g hg).1 gL
  obtain ⟨-, g2⟩ := (p1 g' hg').1 gL'
  have q1 : R.idxOf g < R.idxOf t := by
    have : (R.idxOf g : ℝ) < R.idxOf t := by linarith
    exact_mod_cast this
  have q2 : R.idxOf t < R.idxOf g' := by
    have : (R.idxOf t : ℝ) < R.idxOf g' := by linarith
    exact_mod_cast this
  have tL : t ∈ L := (p1 t ht).2 ⟨by omega, by omega⟩
  have e0 := p3 g hg gL
  have e1 := p3 t ht tL
  have e2 := p3 g' hg' gL'
  have e0' : (R.idxOf g : ℝ) + n = L.idxOf g + x := by exact_mod_cast e0
  have e1' : (R.idxOf t : ℝ) + n = L.idxOf t + x := by exact_mod_cast e1
  have e2' : (R.idxOf g' : ℝ) + n = L.idxOf g' + x := by exact_mod_cast e2
  have hg'' := List.idxOf_lt_length_iff.2 gL'
  -- the statement for L
  have near : ∀ s ∈ L, |(L.idxOf s : ℝ) - L.idxOf t| ≤ r → s ∈ R ∧ (R.idxOf s : ℝ) - R.idxOf t = (L.idxOf s : ℝ) - L.idxOf t := by
    intro s hs h
    obtain ⟨a1, a2⟩ := abs_le.1 h
    have b1 : L.idxOf g < L.idxOf s := by
      have : (L.idxOf g : ℝ) < L.idxOf s := by linarith
      exact_mod_cast this
    have b2 : L.idxOf s < L.idxOf g' := by
      have : (L.idxOf s : ℝ) < L.idxOf g' := by linarith
      exact_mod_cast this
    have sR : s ∈ R := (p2 s hs).2 ⟨by omega, by omega⟩
    have e3 := p3 s sR hs
    have e3' : (R.idxOf s : ℝ) + n = L.idxOf s + x := by exact_mod_cast e3
    exact ⟨sR, by linarith⟩
  have keep : ∀ u ∈ R, |(R.idxOf u : ℝ) - R.idxOf t| ≤ r → u ∈ L ∧ 0 < L.idxOf u := by
    intro u hu h
    obtain ⟨a1, a2⟩ := abs_le.1 h
    have b1 : R.idxOf g < R.idxOf u := by
      have : (R.idxOf g : ℝ) < R.idxOf u := by linarith
      exact_mod_cast this
    have b2 : R.idxOf u < R.idxOf g' := by
      have : (R.idxOf u : ℝ) < R.idxOf g' := by linarith
      exact_mod_cast this
    have uL : u ∈ L := (p1 u hu).2 ⟨by omega, by omega⟩
    have e3 := p3 u hu uL
    exact ⟨uL, by omega⟩
  have lo : r ≤ L.idxOf t := by
    have : (0 : ℝ) ≤ L.idxOf g := Nat.cast_nonneg _
    linarith
  have hi : (L.idxOf t : ℝ) + r ≤ L.length := by
    have : (L.idxOf g' : ℝ) < L.length := by exact_mod_cast hg''
    linarith
  refine ⟨?_, tL⟩
  rcases hbd with rfl | ⟨a, rfl⟩
  · exact ⟨near, lo, hi, keep⟩
  · have ha : a ∉ L := (List.nodup_cons.1 hb).1
    have idx : ∀ s ∈ L, (a :: L).idxOf s = L.idxOf s + 1 := fun s hs =>
      List.idxOf_cons_ne _ fun e => ha (e ▸ hs)
    refine ⟨fun s hs h => ?_, ?_, ?_, fun u hu h => ?_⟩
    · rw [idx t tL] at h ⊢
      rcases List.mem_cons.1 hs with rfl | hs
      · rw [List.idxOf_cons_self] at h
        have := (abs_le.1 h).1
        have : (0 : ℝ) ≤ L.idxOf g := Nat.cast_nonneg _
        push_cast at *
        linarith
      · rw [idx s hs] at h ⊢
        push_cast at h ⊢
        obtain ⟨c1, c2⟩ := near s hs (by rwa [add_sub_add_right_eq_sub] at h)
        exact ⟨c1, by rw [c2]; ring⟩
    · rw [idx t tL]; push_cast; linarith
    · rw [idx t tL]; push_cast [List.length_cons]; linarith
    · obtain ⟨c1, c2⟩ := keep u hu h
      exact ⟨List.mem_cons_of_mem _ c1, by rw [idx u c1]; omega⟩

/-- Three old slots, two of them near t and not on the boundary, one on the boundary and not between them: near t nothing is on the
boundary. -/
theorem out_of {R L : List ℕ} (hR : R.Nodup) (hL : L.Nodup) (hA : Arc R L) {g g' m : ℕ} (hg : g ∈ R) (hg' : g' ∈ R) (hm : m ∈ R)
    (gL : g ∉ L) (gL' : g' ∉ L) (mL : m ∈ L) (h : R.idxOf m < R.idxOf g ∨ R.idxOf g' < R.idxOf m) {u : ℕ} (hu : u ∈ R)
    (h1 : R.idxOf g ≤ R.idxOf u) (h2 : R.idxOf u ≤ R.idxOf g') : u ∉ L := by
  intro uL
  obtain ⟨x, n, b, p1, -, -⟩ := arc_place hA hR hL
  obtain ⟨a1, a2⟩ := (p1 m hm).1 mL
  obtain ⟨b1, b2⟩ := (p1 u hu).1 uL
  rcases h with h | h
  · exact gL ((p1 g hg).2 ⟨by omega, by omega⟩)
  · exact gL' ((p1 g' hg').2 ⟨by omega, by omega⟩)

end CriticalFK.P1879
