import CriticalFK.P2191Side

/-! P2191, part 2: one surface. The places `Here` are dense on every side (`dense_side`) and on every rim (`dense_rim`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2191
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

variable {v : SurfaceInput}

/-! ### Density -/

/-- Between two heights there is a place. -/
def Dense (v : SurfaceInput) (b : S12.Address) (p : S12.PrimaryNode) (l : At) : Prop := ∀ h h' : ℝ, 0 ≤ h → h < h' → h' ≤ lenAt p l → ∃ H ∈ Ioo h h', ∃ d c, Here v b l H d c

theorem dense_side (F : TreeFine v) (S : Sides v) {b p} (hp : nodeAt v b = some p) (hd : Dense v b p none) (s : F14.Side) (t : Cut) (hl : Live p (some (s,t))) : Dense v b p (some (s,t)) := by
  have start : Dense v b p (some (s,origin)) := by
    intro h h' h0 h1 h2
    simp only [lenAt, ite_true] at h2
    obtain ⟨a1,a2,a3⟩ := aim_range F hp
    -- a piece of the rim which goes to the interval, on one side of the target
    have go : ∀ r r' : ℝ, 0 ≤ r → r < r' → r' ≤ perimOf p → (∀ y ∈ Ioo r r', y ≠ aimOf p ∧ fall s (perimOf p) (aimOf p) y ∈ Ioo h h') → ∃ H ∈ Ioo h h', ∃ d c, Here v b (some (s,origin)) H d c := by
      intro r r' g1 g2 g3 g4
      obtain ⟨y,hy,d,c,k⟩ := hd r r' g1 g2 g3
      exact ⟨_,(g4 y hy).2,d,c,.start hp k (g4 y hy).1⟩
    cases s
    · rcases lt_or_ge h (aimOf p) with h3 | h3
      · refine go (max 0 (aimOf p - h')) (aimOf p - h) (le_max_left _ _) (max_lt (by linarith) (by linarith)) (by linarith) fun y ⟨g1,g2⟩ => ?_
        have g3 := (max_lt_iff.1 g1).2
        have g4 : y < aimOf p := by linarith
        refine ⟨g4.ne,?_⟩
        simp only [fall, fallLeft, g4, ite_true]
        constructor <;> linarith
      · refine go (aimOf p + perimOf p - h') (aimOf p + perimOf p - h) (by linarith) (by linarith) (by linarith) fun y ⟨g1,g2⟩ => ?_
        have g4 : aimOf p < y := by linarith
        refine ⟨g4.ne',?_⟩
        simp only [fall, fallLeft, g4.not_gt, ite_false]
        constructor <;> linarith
    · rcases lt_or_ge h (perimOf p - aimOf p) with h3 | h3
      · refine go (aimOf p + h) (min (perimOf p) (aimOf p + h')) (by linarith) (lt_min (by linarith) (by linarith)) (min_le_left _ _) fun y ⟨g1,g2⟩ => ?_
        have g3 := (lt_min_iff.1 g2).2
        have g4 : aimOf p < y := by linarith
        refine ⟨g4.ne',?_⟩
        simp only [fall, fallRight, g4, ite_true]
        constructor <;> linarith
      · refine go (h + aimOf p - perimOf p) (h' + aimOf p - perimOf p) (by linarith) (by linarith) (by linarith) fun y ⟨g1,g2⟩ => ?_
        have g4 : y < aimOf p := by linarith
        refine ⟨g4.ne,?_⟩
        simp only [fall, fallRight, g4.not_gt, ite_false]
        constructor <;> linarith
  by_cases h0 : t = origin
  · subst h0; exact start
  intro h h' g0 g1 g2
  simp only [lenAt, h0, ite_false] at g2
  obtain ⟨H,⟨k1,k2⟩,k⟩ := S.arcs b p s t hp hl.1 hl.2 h h' g0 g1 g2
  rcases k with k | ⟨n,τ,L,e1,e2,e3,e4,e5⟩
  · have hle := origin_le hl.2
    have q : lowLim (path p) s origin t ≤ perimOf p := by
      have q1 := low_left (path p) s (le_refl' origin) hle
      rw [show origin = ((0:ℝ≥0),true) from rfl, low_self] at q1
      exact q1.trans (side_le_perim S F hp s).le
    obtain ⟨H',⟨m1,m2⟩,d,c,m3⟩ := start h (min h' (lowLim (path p) s origin t)) g0 (lt_min g1 (k1.trans k)) (by simpa [lenAt] using (min_le_right _ _).trans q)
    exact ⟨H',⟨m1,m2.trans_le (min_le_left _ _)⟩,d,c,.stay hp m3 hle hl.1 (m2.trans_le (min_le_right _ _))⟩
  · have hL := (kid_jump hp e1).2.2.1
    have := Here.ring hp e1 (c := (sideVal (path p) s τ - H) / L) (div_pos (by linarith) hL) ((div_lt_one hL).2 (by linarith))
    rw [div_mul_cancel₀ _ hL.ne', sub_sub_cancel] at this
    exact ⟨H,⟨k1,k2⟩,_,_,.stay hp this e2 hl.1 e5⟩

/-- The whole ring. -/
theorem dense_ring {s : F14.Side} {L h h' : ℝ} (h0 : 0 ≤ h) (h1 : h < h') (h2 : h' ≤ L) : ∃ c, 0 < c ∧ c < 1 ∧ onRing s L c ∈ Ioo h h' := by
  have hL : 0 < L := by linarith
  cases s
  · refine ⟨1 - ((h + h') / 2) / L,?_,?_,?_⟩
    · rw [sub_pos, div_lt_one hL]; linarith
    · rw [sub_lt_self_iff]; exact div_pos (by linarith) hL
    · simp only [onRing, sub_sub_cancel, div_mul_cancel₀ _ hL.ne']
      constructor <;> linarith
  · refine ⟨((h + h') / 2) / L,div_pos (by linarith) hL,(div_lt_one hL).2 (by linarith),?_⟩
    simp only [onRing, div_mul_cancel₀ _ hL.ne']
    constructor <;> linarith

/-- An interval of the rim of a bridged child is an interval of the side. -/
theorem kid_piece {s : F14.Side} {A B h h' : ℝ} (h0 : 0 ≤ h) (h1 : h < h') (h2 : h' ≤ A - B) : ∃ k k', B ≤ k ∧ k < k' ∧ k' ≤ A ∧ ∀ H ∈ Ioo k k', onKid s A B H ∈ Ioo h h' := by
  cases s
  · exact ⟨A - h',A - h,by linarith,by linarith,by linarith,fun H ⟨a,b⟩ => ⟨by simp only [onKid]; linarith,by simp only [onKid]; linarith⟩⟩
  · exact ⟨B + h,B + h',by linarith,by linarith,by linarith,fun H ⟨a,b⟩ => ⟨by simp only [onKid]; linarith,by simp only [onKid]; linarith⟩⟩

/-- **The places are dense on the rim** of every caller which has a place on its rim, and whose ancestors have one. -/
theorem dense_rim (F : TreeFine v) (S : Sides v) (G : S12.Address → Prop) (h0 : ∀ b n, G (kid b n) → G b) (h1 : ∀ b, G b → ∃ H d c, Here v b none H d c) :
    ∀ k b p, b.length ≤ k → G b → nodeAt v b = some p → Dense v b p none := by
  intro k
  induction k with
  | zero =>
    intro b p hk _ hp h h' g0 g1 g2
    obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hk)
    obtain ⟨c,c0,c1,c2⟩ := dense_ring (s := .right) g0 g1 g2
    exact ⟨_,c2,_,_,.blue hp c0 c1⟩
  | succ k ih =>
    intro b p hk hG hp
    obtain ⟨H,d,c,hH⟩ := h1 b hG
    generalize hl : (none : At) = l at hH
    cases hH with
    | blue =>
      intro h h' g0 g1 g2
      obtain ⟨c,c0,c1,c2⟩ := dense_ring (s := .right) g0 g1 g2
      exact ⟨_,c2,_,_,.blue hp c0 c1⟩
    | red =>
      intro h h' g0 g1 g2
      obtain ⟨c,c0,c1,c2⟩ := dense_ring (s := .left) g0 g1 g2
      exact ⟨_,c2,_,_,.red hp c0 c1⟩
    | @whole b n s τ L _ hK =>
      intro h h' g0 g1 g2
      obtain ⟨-,c',e1,-,e3⟩ := id hK
      cases Option.some.inj (e1.symm.trans hp)
      obtain ⟨c,c0,c1,c2⟩ := dense_ring (s := s) g0 g1 g2
      rw [show lenAt p none = L from e3] at c2
      exact ⟨_,c2,_,_,.whole hK c0 c1⟩
    | start => cases hl
    | ring => cases hl
    | stay => cases hl
    | @born b p₁ n s τ L _ _ _ hq hK =>
      intro h h' g0 g1 g2
      obtain ⟨-,c',e1,-,e3⟩ := id hK
      cases Option.some.inj (e1.symm.trans hp)
      obtain ⟨k1,k2,k3,k4⟩ := kid_jump hq hK
      simp only [Bool.false_eq_true, ite_false] at k4
      have hb := ih b p₁ (by rw [kid_len] at hk; omega) (h0 b n hG) hq
      have hs := dense_side F S hq hb s (τ,false) ⟨k2,fun _ => k1⟩
      obtain ⟨a,a',q1,q2,q3,q4⟩ := kid_piece (s := s) (A := valAt (path p₁) s (τ,false)) (B := sideVal (path p₁) s τ) g0 g1 (by
        have : lenAt p none = L := e3
        rw [this] at g2; linarith)
      obtain ⟨H,hH,d,c,hh⟩ := hs a a' ((S.pos _ _ s _ hq k2).le.trans q1) q2 (q3.trans (val_le_len S F hq s _))
      exact ⟨_,q4 H hH,d,c,.born hq hK hh (lt_of_le_of_lt q1 hH.1) (hH.2.trans_le q3)⟩

end CriticalFK.P2191
