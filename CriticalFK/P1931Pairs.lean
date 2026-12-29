import CriticalFK.P1931Names
import CriticalFK.P1931Fat
import CriticalFK.P1927Match

/-! P1931: the pairs of flags over the step of the aperture, and what lies across their links. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

section One
variable {l : List ℕ} {g : ℕ} {side : F14.Side} {runs : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
  (H : RingOne W e P l g side runs lk bse rt)
include H

theorem ring_next {i u} (h : W.Seam e i true u) (hi : i + 1 < (wd l).length) : W.Seam e (i+1) false (across M.1.val 1 u) := by
  have h1 := H.R.flip1 i hi
  rw [(H.seam.1 h).2] at h1
  exact H.seam.2 ⟨hi, h1.symm⟩

theorem ring_prev {i u} (h : W.Seam e (i+1) false u) : W.Seam e i true (across M.1.val 1 u) := by
  obtain ⟨hi, hu⟩ := H.seam.1 h
  obtain ⟨v, hv⟩ := H.R.inl i (by omega) true
  have h1 := H.R.flip1 i hi
  rw [hv, hu] at h1
  have h2 : across M.1.val 1 v = u := Sum.inl.inj h1
  rw [← h2, P70.across_involutive]
  exact H.seam.2 ⟨by omega, hv⟩

theorem mid_gap' {i b u} (h1 : basePos l (g - seamNear e P + 1) ≤ i) (h2 : i ≤ basePos l (g + seamNear e P)) (hu : W.Seam e i b u) : W.Gap e r P u := by
  refine .inr (.inr ⟨i, b, ?_⟩)
  rw [H.D.seam]; exact ⟨h1, h2, hu⟩
end One

section Main
variable {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')
include D

/-- Pairs over the step of the aperture lie in one step of the helper or in a recorded chunk. -/
theorem seam_pair {u u'} (h : Rel W W' e r P u u') (hu : u ∈ W.seamFlags ∨ u' ∈ W'.seamFlags) :
    (∃ y, helperInner e r ≤ y ∧ y < helperOuterCut e r ∧ StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (P1927.stp W.run y) u u') ∨
    e.kind = .positive ∧ ∀ {l l' : List ℕ} {g g' : ℕ} {side side' : F14.Side} {runs runs' : List ℕ} {lk : ℕ → Bool → TutteSide M} {bse : ℕ → TutteSide M} {rt : Bool → TutteSide M}
      {lk' : ℕ → Bool → TutteSide M'} {bse' : ℕ → TutteSide M'} {rt' : Bool → TutteSide M'},
      RingOne W e P l g side runs lk bse rt → RingOne W' e P l' g' side' runs' lk' bse' rt' → ∃ s k b, ChP W W' e P l l' g g' s k b u u' := by
  rcases rel_loc D.tw D.big h with ⟨x, x', hx, h3⟩ | ⟨y, hy, h3⟩ | ⟨s, k, b, h3, h4, h5⟩
  · have := main_flag D.tw D.big hx h3
    exact (hu.elim this.2.2.1 this.2.2.2).elim
  · obtain ⟨-, -, p3, p4, -⟩ := inner_pair D.tw D.big hy
    exact .inl ⟨y, p3, p4, h3⟩
  · refine .inr ⟨h4.1, fun {l l' g g' side side' runs runs' lk bse rt lk' bse' rt'} H H' => ⟨s, k, b, ?_, ?_, ?_⟩⟩
    · unfold spot at h3; rw [corner_cor H'.D.seam, H'.D.seam] at h3; exact h3
    · unfold spot at h4; rw [corner_cor H.D.seam, H.D.seam] at h4; exact h4
    · unfold spot at h5; rw [corner_cor H'.D.seam, H'.D.seam] at h5; exact h5

theorem seam_relS {u u'} (h : Rel W W' e r P u u') (hu : u' ∈ W'.seamFlags) : RelS W W' e r P u u' := by
  rcases seam_pair D h (.inr hu) with ⟨y, h1, h2, h3⟩ | ⟨hp, h1⟩
  · obtain ⟨K, HD, hK⟩ := helper_duo D
    exact HD.rels y y (.inr ⟨y - helperInner e r, by omega, by omega, by omega⟩) u u' ((hK y h1 h2 u u').2 h3)
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    obtain ⟨s, k, b, h2⟩ := h1 H H'
    exact chP_relS D H H' hp h2

theorem seam_right {u u' v'} (hu : u ∈ W.seamFlags) (h : Rel W W' e r P u u') (h' : Rel W W' e r P u v') : u' = v' := by
  have lg := D.tw.ok.long
  have usd : ∀ {y}, y < helperOuterCut e r → ∀ {t t'}, StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (P1927.stp W.run y) t t' →
      helperInner e r ≤ y → Own (W.inner.state y) (W.inner.state (y+1)) t ∧ .inl t ∈ range W.used.dart := by
    intro y hy t t' h3 h4
    obtain ⟨K, HD, hK⟩ := helper_duo D
    have m := (HD.pars y y (.inr ⟨y - helperInner e r, by omega, by omega, by omega⟩)).mem ((hK y h4 hy t t').2 h3)
    exact ⟨⟨m.1, m.2.2.1⟩, (inner_used D.tw.ok (by omega) m.1).2⟩
  rcases seam_pair D h (.inl hu) with ⟨y, h1, h2, h3⟩ | ⟨hp, h1⟩ <;> rcases seam_pair D h' (.inl hu) with ⟨y₂, h1', h2', h3'⟩ | ⟨hp', h1'⟩
  · have := (innerW D.tw.ok).own_unique (by omega) (by omega) (usd h2 h3 h1).1 (usd h2' h3' h1').1
    subst this
    obtain ⟨K, HD, hK⟩ := helper_duo D
    exact Sum.inl.inj ((HD.pars y y (.inr ⟨y - helperInner e r, by omega, by omega, by omega⟩)).right ((hK y h1 h2 u u').2 h3) ((hK y h1 h2 u v').2 h3'))
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp'
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp'
    obtain ⟨s, k, b, h4⟩ := h1' H H'
    exact ((ring_seam D.tw.ok h4.2.1).2 (usd h2 h3 h1).2).elim
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    obtain ⟨s, k, b, h4⟩ := h1 H H'
    exact ((ring_seam D.tw.ok h4.2.1).2 (usd h2' h3' h1').2).elim
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    obtain ⟨s, k, b, h4⟩ := h1 H H'
    obtain ⟨s', k', b', h5⟩ := h1' H H'
    have Q := D.nums hp H H'
    obtain ⟨e1, rfl⟩ := seam_place D.tw.ok D.big h4.2.1 h5.2.1
    obtain ⟨rfl, rfl⟩ := inCh_inj (by have := Q.room; omega) (by have := Q.room; omega) (by have := Q.big; omega) (Q.inCh.2 h4.1) (Q.inCh.2 h5.1) e1
    exact Sum.inl.inj ((H'.seam.1 h4.2.2).2.symm.trans (H'.seam.1 h5.2.2).2)

/-- **Across a link.** -/
theorem seam_link {u u'} (h : Rel W W' e r P u u') (hu : u' ∈ W'.seamFlags) : Rel W W' e r P (across M.1.val 1 u) (across M'.1.val 1 u') ∨
    (range (flagInclusion M.1.val (across M.1.val 1 u)) ⊆ Near W e r P ∧ W'.Gap e r P (across M'.1.val 1 u')) ∨
    (range (flagInclusion M.1.val (across M.1.val 1 u)) ⊆ Far W e r P ∧ Out W W' e r P (across M'.1.val 1 u')) := by
  rcases seam_pair D h (.inr hu) with ⟨y, h1, h2, h3⟩ | ⟨hp, h1⟩
  · obtain ⟨K, HD, hK⟩ := helper_duo D
    have ret : Ret (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r) y y := .inr ⟨y - helperInner e r, by omega, by omega, by omega⟩
    exact .inl (HD.rels y y ret _ _ ((HD.pars y y ret).flip ((hK y h1 h2 u u').2 h3))).1
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    obtain ⟨s, k, b, h2, h3, h4⟩ := h1 H H'
    have Q := D.nums hp H H'
    obtain ⟨-, r1, r2⟩ := Q.chunk s
    have r3 := Q.room
    have r4 := Q.room'
    have r5 := Q.big
    have e1 := Q.base s (j := seamFar e P - seamNear e P + 1) le_rfl
    have len := (List.getElem?_eq_some_iff.1 (at_base l _ r1).1).1
    have len' := (List.getElem?_eq_some_iff.1 (at_base l' _ r2).1).1
    have h2' := Q.inCh.2 h2
    cases b
    · rcases Nat.eq_zero_or_pos k with rfl | h0
      · have a1 := ring_prev H h3
        have a2 := ring_prev H' h4
        right
        cases s
        · right
          simp only [cor, Bool.false_eq_true, ite_false] at a1 a2
          exact ⟨out_far D hp H (.inl le_rfl) a1, (outs_place D.tw.ok' D.big H'.D a2 (by omega) (.inl (by omega))).1⟩
        · left
          simp only [cor, ite_true] at a1 a2
          exact ⟨mid_near D hp H (basePos_mono l (by omega)) le_rfl a1, mid_gap' H' (basePos_mono l' (by omega)) le_rfl a2⟩
      · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k-1, by omega⟩
        left
        exact chP_rel D H H' hp (s := s) (k := k) (b := true) ⟨by unfold InCh at h2 ⊢; omega, ring_prev H h3, ring_prev H' h4⟩
    · unfold InCh at h2 h2'
      have a1 := ring_next H h3 (by omega)
      have a2 := ring_next H' h4 (by omega)
      by_cases h0 : basePos l' (cor g' (seamNear e P) (seamFar e P) s) + 1 + k + 1 < basePos l' (cor g' (seamNear e P) (seamFar e P) s + (seamFar e P - seamNear e P + 1))
      · left
        exact chP_rel D H H' hp (s := s) (k := k+1) (b := false) ⟨h0, a1, a2⟩
      · rw [show basePos l (cor g (seamNear e P) (seamFar e P) s) + 1 + k + 1 = basePos l (cor g (seamNear e P) (seamFar e P) s + (seamFar e P - seamNear e P + 1)) by omega] at a1
        rw [show basePos l' (cor g' (seamNear e P) (seamFar e P) s) + 1 + k + 1 = basePos l' (cor g' (seamNear e P) (seamFar e P) s + (seamFar e P - seamNear e P + 1)) by omega] at a2
        right
        cases s
        · left
          simp only [cor, Bool.false_eq_true, ite_false] at a1 a2
          rw [show g - seamFar e P + (seamFar e P - seamNear e P + 1) = g - seamNear e P + 1 by omega] at a1
          rw [show g' - seamFar e P + (seamFar e P - seamNear e P + 1) = g' - seamNear e P + 1 by omega] at a2
          exact ⟨mid_near D hp H le_rfl (basePos_mono l (by omega)) a1, mid_gap' H' le_rfl (basePos_mono l' (by omega)) a2⟩
        · right
          simp only [cor, ite_true] at a1 a2
          rw [show g + seamNear e P + (seamFar e P - seamNear e P + 1) = g + seamFar e P + 1 by omega] at a1
          rw [show g' + seamNear e P + (seamFar e P - seamNear e P + 1) = g' + seamFar e P + 1 by omega] at a2
          exact ⟨out_far D hp H (.inr le_rfl) a1, (outs_place D.tw.ok' D.big H'.D a2 (by omega) (.inr (by omega))).1⟩

/-- Across a link of an omitted near flag. -/
theorem seam_gap {u'} (h : W'.Gap e r P u') (hu : u' ∈ W'.seamFlags) : ¬ Out W W' e r P (across M'.1.val 1 u') := by
  have hk' := D.tw.ok'
  have c' := hk'.cuts
  have io := D.big.io₂
  have io₁ := D.big.io₁
  have hA' := step_out hk'
  have lg := hk'.long
  have hh := D.big.helper2
  have z := innerW hk'
  rcases gap_own hk' D.big h with ⟨x₂, h6, h7, h8⟩ | ⟨y₂, h6, h8⟩ | ⟨i, b, h6, h8⟩
  · exact (own_not_seam hk' (by omega) (by omega) h8 hu).elim
  · exact fun h1 => h1.1 (inner_gap hk' D.big h6 (own_link (z.geo _ (by omega)) (z.geo (y₂+1) (by omega)) h8))
  · have hp := h8.1
    obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    have Q := D.nums hp H H'
    have r3 := Q.room
    have r4 := Q.room'
    have key : ∀ {i b t}, W'.Seam e i b t → basePos l' (g' - seamFar e P) < i → i < basePos l' (g' + seamFar e P + 1) → ¬ Out W W' e r P t := by
      intro i b t ht a1 a2 ho
      rcases place_tri (l := l') (g := g') (a := seamNear e P) (b := seamFar e P) i with a3 | ⟨s, k, a3, rfl⟩ | a3 | a3
      · exact ho.1 (mid_gap' H' a3.1 a3.2 ht)
      · obtain ⟨u, a4⟩ := chP_total' D H H' hp a3 ht
        exact ho.2 ⟨u, chP_rel D H H' hp a4⟩
      · omega
      · omega
    unfold Middle at h6
    rw [H'.D.seam] at h6
    dsimp only at h6
    have b1 := basePos_lt (l := l') (show g' - seamFar e P < g' - seamFar e P + 1 by omega) (by omega)
    have b2 := basePos_lt (l := l') (show g' - seamFar e P + 1 < g' - seamNear e P + 1 by omega) (by omega)
    have b3 := basePos_lt (l := l') (show g' + seamNear e P < g' + seamNear e P + 1 by omega) (by omega)
    have b4 := basePos_lt (l := l') (show g' + seamNear e P + 1 < g' + seamFar e P + 1 by omega) (by omega)
    cases b
    · obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i-1, by omega⟩
      exact key (ring_prev H' h8) (by omega) (by omega)
    · have len' := (List.getElem?_eq_some_iff.1 (at_base l' (g' + seamFar e P + 1) (by omega)).1).1
      exact key (ring_next H' h8 (by omega)) (by omega) (by omega)
end Main

end CriticalFK.P1931
