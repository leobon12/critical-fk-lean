import CriticalFK.P1931Pairs
import CriticalFK.P1931Edges

/-! P1931: the clauses of `P1488.MatchOn` for the flags over the step of the aperture. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1931
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488 P1927

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'} {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}
  {N F κ d Λ c δ₀ δ₁ δ₀' δ₁' : ℤ} (D : HData W W' e r P R N F κ d Λ c δ₀ δ₁ δ₀' δ₁')
include D

/-- Across a base of the step of the aperture. -/
theorem seam_base {u' : Flag n'} (hu : u' ∈ W'.seamFlags) {p} (hp : barycentric p (bi M' u') = 0) :
    (∃ u, Rel W W' e r P u u' ∧ Rel W W' e r P (across M.1.val (bi M' u') u) (across M'.1.val (bi M' u') u')) ∨
    ((W'.Gap e r P u' ∨ ∃ u, Rel W W' e r P u u' ∧ flagInclusion M.1.val u p ∈ W.near e r P) ∧ (W'.Gap e r P (across M'.1.val (bi M' u') u') ∨ ∃ w, Rel W W' e r P w (across M'.1.val (bi M' u') u')) ∧
      ∀ w, Rel W W' e r P w (across M'.1.val (bi M' u') u') → flagInclusion M.1.val w p ∈ W.near e r P) ∨
    ((Out W W' e r P u' ∨ ∃ u, Rel W W' e r P u u' ∧ flagInclusion M.1.val u p ∈ W.far e r P) ∧ (Out W W' e r P (across M'.1.val (bi M' u') u') ∨ ∃ w, Rel W W' e r P w (across M'.1.val (bi M' u') u')) ∧
      ∀ w, Rel W W' e r P w (across M'.1.val (bi M' u') u') → flagInclusion M.1.val w p ∈ W.far e r P) := by
  have tw := D.tw
  have hb := D.big
  have hfl : bs M' (across M'.1.val (bi M' u') u') = tutteFlip M' (bs M' u') := other_eq u'
  have hbi := bi_across (M' := M') u'
  have pt : ∀ {A : Set (FlagSphere M.1.val)} {t v'}, Sim M M' t v' → bi M' v' = bi M' u' → tutteSideTrace M (bs M t) ⊆ A → flagInclusion M.1.val t p ∈ A := fun h1 h2 h3 =>
    h3 (on_base (by rw [bi_sim h1, h2]; exact hp))
  rcases seam_edge D hu with ⟨s, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have pick : ∀ {s} {v' : Flag n'}, TR (RelS W W' e r P) s (bs M' v') → ∃ t, RelS W W' e r P t v' ∧ bs M t = s := by
      rintro s v' ⟨t, t', h3, rfl, h4⟩
      rcases same_tri h4 with rfl | rfl
      · exact ⟨t, h3, rfl⟩
      · exact ⟨_, h3.sm, congrArg Sum.inr (P70.triangleOf_seam M t)⟩
    obtain ⟨u, h3, rfl⟩ := pick h1
    rw [← hfl] at h2
    obtain ⟨x, h4, h5⟩ := pick h2
    have hbu := bi_sim h3.2.2
    refine ⟨u, h3.1, ?_⟩
    have : x = across M.1.val (bi M' u') u := by
      rw [← hbu]
      refine tri_bit (h5.trans (other_eq u).symm) ?_
      rw [h4.2.2.1, bit_other (bi_ne _), bit_other (bi_ne _), h3.2.2.1]
    exact this ▸ h4.1
  · right; left
    rw [← hfl] at h2
    have c2 := cls_near tw hb h2
    refine ⟨(cls_near tw hb h1).imp_right fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, pt h4 rfl h5⟩, c2.imp_right fun ⟨t, h3, _⟩ => ⟨t, h3⟩, fun w hw => ?_⟩
    rcases c2 with h3 | ⟨t, h3, h4, h5⟩
    · exact (rel_gap tw hb hw h3).elim
    · cases rel_left tw hb hw h3; exact pt h4 hbi h5
  · right; right
    rw [← hfl] at h2
    have c2 := cls_far h2
    refine ⟨(cls_far h1).imp_right fun ⟨t, h3, h4, h5⟩ => ⟨t, h3, pt h4 rfl h5⟩, c2.imp_right fun ⟨t, h3, _⟩ => ⟨t, h3⟩, fun w hw => ?_⟩
    rcases c2 with h3 | ⟨t, h3, h4, h5⟩
    · exact (h3.2 ⟨w, hw⟩).elim
    · cases rel_left tw hb hw h3; exact pt h4 hbi h5

/-- Pairs over the step of the aperture lie there in both stages. -/
theorem seam_both {u u'} (h : Rel W W' e r P u u') (hu : u ∈ W.seamFlags ∨ u' ∈ W'.seamFlags) : u ∈ W.seamFlags ∧ u' ∈ W'.seamFlags := by
  by_contra h1
  have h2 := rel_main D.tw.ok D.tw.ok' (twin_nums D.big D.tw) h (by tauto)
  obtain ⟨x, x', hx, h3⟩ := h2
  have := main_flag D.tw D.big hx h3
  exact hu.elim this.2.2.1 this.2.2.2

/-- Every flag of the first stage over the step of the aperture is near, far or named. -/
theorem seam_first {u : Flag n} (hu : u ∈ W.seamFlags) : range (flagInclusion M.1.val u) ⊆ Near W e r P ∨
    range (flagInclusion M.1.val u) ⊆ Far W e r P ∨ ∃ u', Rel W W' e r P u u' := by
  have hk := D.tw.ok
  have lg := hk.long
  rcases seam_cases hk hu with h | ⟨hp, h⟩
  · have z := innerW hk
    have h1 : .inl u ∈ range (W.inner.state 0).dart := by
      rw [inner0 hk]
      refine (inl_flags hk.polyGeo).1 ?_
      rw [D.tw.whole.1]; exact (inl_flags (P1927.used_geo hk)).2 h
    rcases Walk.owner (S := W.inner.state) (Nat.zero_le _) (le_refl W.run.steps.length) h1 with ⟨y, -, hy, h2⟩ | h2
    · have pc := own_piece (z.geo y hy.le) (z.step y hy) h2
      rcases lt_or_ge y (helperInner e r) with h3 | h3
      · exact .inl (pc.trans ((near_inner h3).trans (subset_fat _ _)))
      rcases lt_or_ge y (helperOuterCut e r) with h4 | h4
      · obtain ⟨K, HD, hK⟩ := helper_duo D
        have ret : Ret (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r) y y := .inr ⟨y - helperInner e r, by omega, by omega, by omega⟩
        obtain ⟨s', hs'⟩ := (HD.pars y y ret).total h2.1 h2.2
        rcases (HD.pars y y ret).kind hs' with ⟨t, u', e1, rfl⟩ | ⟨_, _, e1, -⟩
        · cases e1; exact .inr (.inr ⟨u', (HD.rels y y ret _ _ hs').1⟩)
        · cases e1
      · exact .inr (.inl (pc.trans ((far_tail h4 hy).trans (subset_fat _ _))))
    · refine .inr (.inl (((flag_cell ((inl_flags (z.geo _ le_rfl)).2 h2)).trans ?_).trans (subset_fat _ _)))
      exact inner_far hk lg le_rfl
  · obtain ⟨l, g, side, runs, lk, bse, rt, H⟩ := ring_one D.tw.ok D.big hp
    obtain ⟨l', g', side', runs', lk', bse', rt', H'⟩ := ring_one D.tw.ok' D.big hp
    obtain ⟨i, b, hi, h1⟩ := h H
    have h2 : W.Seam e i b u := H.seam.2 ⟨hi, h1⟩
    have Q := D.nums hp H H'
    have r3 := Q.room
    rcases place_tri (l := l) (g := g) (a := seamNear e P) (b := seamFar e P) i with a3 | ⟨s, k, a3, rfl⟩ | a3 | a3
    · exact .inl (mid_near D hp H a3.1 a3.2 h2)
    · obtain ⟨u', a4⟩ := chP_total D H H' hp a3 h2
      exact .inr (.inr ⟨u', chP_rel D H H' hp a4⟩)
    · exact .inr (.inl (out_far D hp H a3 h2))
    · omega

theorem seam_step {u u' p i} (hu : u' ∈ W'.seamFlags) (h : Rel W W' e r P u u') (hp : barycentric p i = 0) :
    Rel W W' e r P (across M.1.val i u) (across M'.1.val i u') ∨
    (flagInclusion M.1.val u p ∈ Near W e r P ∧ ¬ Out W W' e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Near W e r P) ∨
    (flagInclusion M.1.val u p ∈ Far W e r P ∧ ¬ W'.Gap e r P (across M'.1.val i u') ∧
      ∀ w, Rel W W' e r P w (across M'.1.val i u') → flagInclusion M.1.val w p ∈ Far W e r P) := by
  have tw := D.tw
  have hb := D.big
  have rs := seam_relS D h hu
  by_cases h1 : i = 1
  · subst h1
    have pt : flagInclusion M.1.val u p ∈ range (flagInclusion M.1.val (across M.1.val 1 u)) := ⟨p, glue_eq M u 1 hp⟩
    rcases seam_link D h hu with h2 | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact .inl h2
    · exact .inr (.inl ⟨h2 pt, fun ho => ho.1 h3, fun w hw => (rel_gap tw hb hw h3).elim⟩)
    · exact .inr (.inr ⟨h2 pt, h3.1, fun w hw => (h3.2 ⟨w, hw⟩).elim⟩)
  have hbi := bi_sim rs.2.2
  by_cases h2 : i = bi M' u'
  swap
  · rw [seam_eq h1 h2, seam_eq h1 (hbi ▸ h2)]; exact .inl rs.2.1
  subst h2
  rcases seam_base D hu hp with ⟨v, h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
  · cases rel_left tw hb h h3; exact .inl h4
  · rcases h3 with h3 | ⟨v, h3, h6⟩
    · exact (rel_gap tw hb h h3).elim
    · cases rel_left tw hb h h3
      exact .inr (.inl ⟨subset_fat _ _ h6, fun ho => h4.elim ho.1 fun h => ho.2 h, fun w hw => subset_fat _ _ (h5 w hw)⟩)
  · rcases h3 with h3 | ⟨v, h3, h6⟩
    · exact (h3.2 ⟨u, h⟩).elim
    · cases rel_left tw hb h h3
      exact .inr (.inr ⟨subset_fat _ _ h6, fun hg => h4.elim (fun h => h.1 hg) fun ⟨w, hw⟩ => rel_gap tw hb hw hg, fun w hw => subset_fat _ _ (h5 w hw)⟩)

theorem seam_across {t : Flag n'} (h : t ∈ W'.seamFlags) : seam M' t ∈ W'.seamFlags ∧ across M'.1.val 1 t ∈ W'.seamFlags := by
  constructor <;> by_contra h1
  · have := (seam_closed D.tw.ok' h1).1; rw [P70.seam_involutive] at this; exact this h
  · have := (seam_closed D.tw.ok' h1).2; rw [P70.across_involutive] at this; exact this h

/-- **The clauses of the matching for the ring and the disk in use.** -/
theorem match_seam : MatchOn W W' e r P W.seamFlags W'.seamFlags := by
  have tw := D.tw
  have hb := D.big
  refine ⟨fun {u u' v'} h1 h2 h3 => seam_right D h1 h2 h3, fun {u v u'} _ h1 h2 => rel_left tw hb h1 h2, fun {u u'} h1 h2 => (seam_relS D h2 h1).2.2.1,
    fun {u u'} h1 h2 => ⟨seam_disk tw.ok (seam_both D h2 (.inr h1)).1, seam_disk tw.ok' h1⟩, fun {u'} h1 _ => seam_disk tw.ok' h1,
    fun {u u'} _ h2 => rel_gap tw hb h2, ?_, ?_, ?_, fun {u u' p i} h1 h2 h3 _ => seam_step D h1 h2 h3⟩
  · intro u hu
    exact (seam_first D hu).imp (inter_subset_left.trans) (.imp_left (inter_subset_left.trans))
  · intro u' p i hu hg hp _
    have same : ∀ {v'}, W'.Gap e r P v' → ¬ Out W W' e r P v' ∧ ∀ w, Rel W W' e r P w v' → flagInclusion M.1.val w p ∈ Near W e r P := fun h =>
      ⟨fun h1 => h1.1 h, fun w hw => (rel_gap tw hb hw h).elim⟩
    by_cases h1 : i = 1
    · subst h1
      refine ⟨seam_gap D hg hu, fun w hw => ?_⟩
      rcases seam_step D (seam_across D hu).2 hw hp with h2 | h2 | h2
      · rw [P70.across_involutive] at h2; exact (rel_gap tw hb h2 hg).elim
      · exact h2.1
      · rw [P70.across_involutive] at h2; exact (h2.2.1 hg).elim
    by_cases h2 : i = bi M' u'
    swap
    · rw [seam_eq h1 h2]; exact same (gap_seam tw hb hg)
    subst h2
    rcases seam_base D hu hp with ⟨u, h3, -⟩ | ⟨-, h3, h4⟩ | ⟨h3, -, -⟩
    · exact (rel_gap tw hb h3 hg).elim
    · exact ⟨fun ho => h3.elim ho.1 fun h => ho.2 h, fun w hw => subset_fat _ _ (h4 w hw)⟩
    · rcases h3 with h3 | ⟨u, h3, -⟩
      exacts [(h3.1 hg).elim, (rel_gap tw hb h3 hg).elim]
  · intro u' p i hu ho hp _
    by_cases h1 : i = 1
    · subst h1
      refine ⟨fun hg => ?_, fun w hw => ?_⟩
      · have := seam_gap D hg (seam_across D hu).2
        rw [P70.across_involutive] at this; exact this ho
      rcases seam_step D (seam_across D hu).2 hw hp with h2 | h2 | h2
      · rw [P70.across_involutive] at h2; exact (ho.2 ⟨_, h2⟩).elim
      · rw [P70.across_involutive] at h2; exact (h2.2.1 ho).elim
      · exact h2.1
    by_cases h2 : i = bi M' u'
    swap
    · rw [seam_eq h1 h2]
      refine ⟨fun h => ho.1 ?_, fun w hw => (ho.2 ⟨seam M w, ?_⟩).elim⟩
      · have := gap_seam tw hb h
        rwa [P70.seam_involutive] at this
      · have := (seam_relS D hw (seam_across D hu).1).2.1
        rwa [P70.seam_involutive] at this
    subst h2
    rcases seam_base D hu hp with ⟨u, h3, -⟩ | ⟨h3, -, -⟩ | ⟨-, h3, h4⟩
    · exact (ho.2 ⟨u, h3⟩).elim
    · rcases h3 with h3 | ⟨u, h3, -⟩
      exacts [(ho.1 h3).elim, (ho.2 ⟨u, h3⟩).elim]
    · exact ⟨fun hg => h3.elim (fun h => h.1 hg) fun ⟨w, hw⟩ => rel_gap tw hb hw hg, fun w hw => subset_fat _ _ (h4 w hw)⟩

end CriticalFK.P1931
