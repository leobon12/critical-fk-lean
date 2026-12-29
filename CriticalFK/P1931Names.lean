import CriticalFK.P1931Data
import CriticalFK.P1927Loc

/-! P1931: the names of the recorded chunks in both rings, and the pairs of flags over the step of the aperture. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

/-- The first corner of a chunk, and its number of corners. -/
def cor (g a b : ℕ) (c : Bool) : ℕ := if c then g + a else g - b

section Words
variable {l l' : List ℕ} {g g' a b : ℕ} {δ₀ δ₁ δ₀' δ₁' c : ℤ} (N : PosNums l l' g g' a b δ₀ δ₁ δ₀' δ₁' c)
include N

theorem PosNums.chunk (s : Bool) : ((l.drop (cor g a b s)).take (b-a+1) = (l'.drop (cor g' a b s)).take (b-a+1)) ∧
    cor g a b s + (b-a+1) < l.length ∧ cor g' a b s + (b-a+1) < l'.length := by
  obtain ⟨r1, r2, r3⟩ := N.room
  have r4 := N.room'
  cases s
  · exact ⟨N.up, by simp only [cor, Bool.false_eq_true, ite_false]; omega, by simp only [cor, Bool.false_eq_true, ite_false]; omega⟩
  · exact ⟨N.down, by simp only [cor, ite_true]; omega, by simp only [cor, ite_true]; omega⟩

/-- Corresponding corners of a chunk. -/
theorem PosNums.base (s : Bool) {j : ℕ} (hj : j ≤ b-a+1) : (basePos l (cor g a b s + j) : ℤ) - basePos l (cor g a b s) = basePos l' (cor g' a b s + j) - basePos l' (cor g' a b s) := by
  obtain ⟨h1, h2, h3⟩ := N.chunk s
  have := (chunk_eq h1).1 j hj
  rw [basePos_eq (by omega), basePos_eq (by omega), basePos_eq (by omega), basePos_eq (by omega)]
  push_cast; omega

/-- The words agree along the chunk. -/
theorem PosNums.bits (s : Bool) {k : ℕ} (hk : basePos l' (cor g' a b s) + 1 + k < basePos l' (cor g' a b s + (b-a+1))) :
    ∃ x, (wd l)[basePos l (cor g a b s) + 1 + k]? = some x ∧ (wd l')[basePos l' (cor g' a b s) + 1 + k]? = some x := by
  obtain ⟨h1, h2, h3⟩ := N.chunk s
  obtain ⟨q1, q2⟩ := chunk_eq h1
  have hi : basePos l' (cor g' a b s) + 1 + k < (wd l').length := hk.trans_le (by rw [← basePos_all l' le_rfl]; exact basePos_mono l' h3.le)
  obtain ⟨m', hm', h4⟩ := pos_cases l' hi
  have a1 : cor g' a b s ≤ m' := by
    by_contra h
    have := basePos_mono l' (show m' + 1 ≤ cor g' a b s by omega)
    rw [basePos_eq (show m' + 1 ≤ l'.length from hm'), pre_succ hm'] at this
    rw [basePos_eq hm'.le] at h4
    rcases h4 with h4 | ⟨t, ht, h4⟩ <;> omega
  have a2 : m' < cor g' a b s + (b-a+1) := by
    by_contra h
    have := basePos_mono l' (show cor g' a b s + (b-a+1) ≤ m' by omega)
    rcases h4 with h4 | ⟨t, ht, h4⟩ <;> omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le a1
  have e1 := N.base s (j := j) (by omega)
  have e2 := q2 j (by omega)
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hm'] at e2
  have e3 := Option.some.inj e2
  rcases h4 with h4 | ⟨t, ht, h4⟩
  · refine ⟨true, ?_, ?_⟩
    · rw [show basePos l (cor g a b s) + 1 + k = basePos l (cor g a b s + j) by omega]; exact (at_base l _ (by omega)).1
    · rw [h4]; exact (at_base l' _ hm').1
  · refine ⟨false, ?_, ?_⟩
    · rw [show basePos l (cor g a b s) + 1 + k = basePos l (cor g a b s + j) + 1 + t by omega]; exact (at_run l _ (by omega) t (by omega)).1
    · rw [h4]; exact (at_run l' _ hm' t ht).1
end Words

section Main
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')

theorem corner_cor {l g} (h : W.trace.seam W.step (W.label e) = (l, g)) (s : Bool) : W.corner e P s = cor g (seamNear e P) (seamFar e P) s := by
  rw [corner_eq h s]; rfl

/-- A place of a chunk: `s` tells the chunk, `k` the place in it. -/
def InCh (l : List ℕ) (g a b : ℕ) (s : Bool) (k : ℕ) : Prop := basePos l (cor g a b s) + 1 + k < basePos l (cor g a b s + (b-a+1))

theorem PosNums.inCh {l l' : List ℕ} {g g' a b : ℕ} {δ₀ δ₁ δ₀' δ₁' c : ℤ} (N : PosNums l l' g g' a b δ₀ δ₁ δ₀' δ₁' c) {s k} : InCh l g a b s k ↔ InCh l' g' a b s k := by
  have := N.base s (j := b-a+1) le_rfl
  unfold InCh; omega

variable {l l' : List ℕ} {g g' : ℕ} {side side' : F14.Side} {runs runs' : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
    {lk' : ℕ → Bool → TutteSide M'} {bse' : ℕ → TutteSide M'} {rt' : Bool → TutteSide M'}
    (H : RingOne W e P l g side runs lk bse rt) (H' : RingOne W' e P l' g' side' runs' lk' bse' rt')

/-- Two flags of one chunk name. -/
def ChP (W : Stage M) (W' : Stage M') (e : PassageCase) (P : ℝ) (l l' : List ℕ) (g g' : ℕ) (s : Bool) (k : ℕ) (b : Bool) (u : Flag n) (u' : Flag n') : Prop :=
  InCh l' g' (seamNear e P) (seamFar e P) s k ∧ W.Seam e (basePos l (cor g (seamNear e P) (seamFar e P) s) + 1 + k) b u ∧
    W'.Seam e (basePos l' (cor g' (seamNear e P) (seamFar e P) s) + 1 + k) b u'

include D H H'

theorem chP_rel (hp : e.kind = .positive) {s k b u u'} (h : ChP W W' e P l l' g g' s k b u u') : Rel W W' e r P u u' := by
  refine ⟨.chunk s k b, ?_, ?_⟩
  · unfold Stage.Named; dsimp only
    rw [corner_cor H.D.seam, H.D.seam]
    exact ⟨(D.nums hp H H').inCh.2 h.1, h.2.1⟩
  · unfold Stage.Named; dsimp only
    rw [corner_cor H'.D.seam, H'.D.seam]
    exact ⟨h.1, h.2.2⟩

omit D in
theorem chP_sm {s k b u u'} (h : ChP W W' e P l l' g g' s k b u u') : ChP W W' e P l l' g g' s k (!b) (seam M u) (seam M' u') :=
  ⟨h.1, H.D.sm _ _ _ h.2.1, H'.D.sm _ _ _ h.2.2⟩

theorem chP_relS (hp : e.kind = .positive) {s k b u u'} (h : ChP W W' e P l l' g g' s k b u u') : RelS W W' e r P u u' := by
  obtain ⟨x, h1, h2⟩ := (D.nums hp H H').bits s h.1
  refine ⟨chP_rel D H H' hp h, chP_rel D H H' hp (chP_sm H H' h), ring_sim H.R H'.R ?_ h1 h2 (H.seam.1 h.2.1).2 (H'.seam.1 h.2.2).2⟩
  exact ((step_blue D.tw.ok _ (P1927.step_le D.tw.ok)).trans D.tw.blue).trans (step_blue D.tw.ok' _ (P1927.step_le D.tw.ok')).symm

/-- A flag of a chunk of the second ring has a partner. -/
theorem chP_total' (hp : e.kind = .positive) {s k b u'} (h : InCh l' g' (seamNear e P) (seamFar e P) s k)
    (h' : W'.Seam e (basePos l' (cor g' (seamNear e P) (seamFar e P) s) + 1 + k) b u') : ∃ u, ChP W W' e P l l' g g' s k b u u' := by
  obtain ⟨x, h1, h2⟩ := (D.nums hp H H').bits s h
  have hi := (List.getElem?_eq_some_iff.1 h1).1
  obtain ⟨u, hu⟩ := H.R.inl _ hi b
  exact ⟨u, h, H.seam.2 ⟨hi, hu⟩, h'⟩

theorem chP_total (hp : e.kind = .positive) {s k b u} (h : InCh l g (seamNear e P) (seamFar e P) s k)
    (h' : W.Seam e (basePos l (cor g (seamNear e P) (seamFar e P) s) + 1 + k) b u) : ∃ u', ChP W W' e P l l' g g' s k b u u' := by
  have h := (D.nums hp H H').inCh.1 h
  obtain ⟨x, h1, h2⟩ := (D.nums hp H H').bits s h
  have hi := (List.getElem?_eq_some_iff.1 h2).1
  obtain ⟨u', hu⟩ := H'.R.inl _ hi b
  exact ⟨u', h, h', H'.seam.2 ⟨hi, hu⟩⟩
end Main

/-- The two chunks do not overlap. -/
theorem inCh_inj {l : List ℕ} {g a b : ℕ} (hab : a ≤ b) (hbg : b ≤ g) (ha : 0 < a) {s s' k k'} (h : InCh l g a b s k) (h' : InCh l g a b s' k')
    (e : basePos l (cor g a b s) + 1 + k = basePos l (cor g a b s') + 1 + k') : s = s' ∧ k = k' := by
  have key : ∀ {k k'}, InCh l g a b false k → basePos l (cor g a b false) + 1 + k = basePos l (cor g a b true) + 1 + k' → False := by
    intro k k' h1 h2
    unfold InCh at h1
    simp only [cor, Bool.false_eq_true, ite_false, ite_true] at h1 h2
    have := basePos_mono l (show g - b + (b-a+1) ≤ g + a by omega); omega
  cases s <;> cases s'
  · exact ⟨rfl, by omega⟩
  · exact (key h e).elim
  · exact (key h' e.symm).elim
  · exact ⟨rfl, by omega⟩

/-- Where a place of the ring lies. -/
theorem place_tri {l : List ℕ} {g a b : ℕ} (i : ℕ) :
    (basePos l (g - a + 1) ≤ i ∧ i ≤ basePos l (g + a)) ∨ (∃ s k, InCh l g a b s k ∧ i = basePos l (cor g a b s) + 1 + k) ∨
      (i ≤ basePos l (g - b) ∨ basePos l (g + b + 1) ≤ i) ∨ ¬ (a ≤ b ∧ b ≤ g) := by
  by_cases h0 : a ≤ b ∧ b ≤ g
  swap
  · exact .inr (.inr (.inr h0))
  by_cases h1 : i ≤ basePos l (g - b)
  · exact .inr (.inr (.inl (.inl h1)))
  by_cases h2 : basePos l (g + b + 1) ≤ i
  · exact .inr (.inr (.inl (.inr h2)))
  by_cases h3 : i < basePos l (g - a + 1)
  · refine .inr (.inl ⟨false, i - basePos l (g - b) - 1, ?_, ?_⟩)
    · unfold InCh; simp only [cor, Bool.false_eq_true, ite_false]; rw [show g - b + (b - a + 1) = g - a + 1 by omega]; omega
    · simp only [cor, Bool.false_eq_true, ite_false]; omega
  by_cases h4 : i ≤ basePos l (g + a)
  · exact .inl ⟨by omega, h4⟩
  · refine .inr (.inl ⟨true, i - basePos l (g + a) - 1, ?_, ?_⟩)
    · unfold InCh; simp only [cor, ite_true]; rw [show g + a + (b - a + 1) = g + b + 1 by omega]; omega
    · simp only [cor, ite_true]; omega

end CriticalFK.P1931
