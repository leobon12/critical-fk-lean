import CriticalFK.P1927Edges

/-! P1927: the clauses of `P1488.MatchOn` for the flags off the step of the aperture. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem seam_closed (hk : W.Ok e r P) {t : Flag n} (h : t ∉ W.seamFlags) : seam M t ∉ W.seamFlags ∧ across M.1.val 1 t ∉ W.seamFlags := by
  have w := mainW hk
  constructor <;> intro h1 <;> apply h <;> rw [seam_iff hk] at h1 ⊢
  · refine h1.imp (fun h => ⟨h.1, ?_⟩) (fun h => ⟨h.1, ?_⟩)
    · have := own_seam (w.geo _ h.1.le) (w.geo (W.step+1) h.1) h.2
      rwa [P70.seam_involutive] at this
    · have := (has_seam (w.geo _ le_rfl) h.2).1
      rwa [P70.seam_involutive] at this
  · refine h1.imp (fun h => ⟨h.1, ?_⟩) (fun h => ⟨h.1, ?_⟩)
    · have := own_link (w.geo _ h.1.le) (w.geo (W.step+1) h.1) h.2
      rwa [P70.across_involutive] at this
    · have : .inl (across M.1.val 1 (across M.1.val 1 t)) ∈ range (W.main.state W.trace.steps.length).dart := mem_flip (w.geo _ le_rfl) h.2
      rwa [P70.across_involutive] at this

theorem bi_across (u' : Flag n') : bi M' (across M'.1.val (bi M' u') u') = bi M' u' := by
  have : P84.Occ M' (across M'.1.val (bi M' u') u') ↔ P84.Occ M' u' := by
    rcases P84.side_cases M' u' (bi M' u') with h | h | h
    · exact (bi_ne _ h).elim
    · exact h.2
    · exact h.2.1
  unfold bi at this ⊢; simp only [this]

variable (hb : Big e r P) {tw : Twins W W' e r P R} {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S)
  (hS : ∀ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' →
      ∀ t t', S x (.inl t) (.inl t') ↔ StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) t t')

section Same
include hb H hS

/-- Pairs off the step of the aperture come from one retained step. -/
theorem off_pair {u u'} (h : Rel W W' e r P u u') (h1 : u ∉ W.seamFlags ∨ u' ∉ W'.seamFlags) :
    ∃ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' ∧ S x (.inl u) (.inl u') := by
  obtain ⟨x, x', hx, h2⟩ := rel_main tw.ok tw.ok' (twin_nums hb tw) h h1
  exact ⟨x, x', hx, (hS x x' hx u u').2 h2⟩

theorem pair_off {x x' u u'} (hx : Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x')
    (h : S x (.inl u) (.inl u')) : Rel W W' e r P u u' := main_rel tw hb hx ((hS x x' hx u u').1 h)

theorem rel_link {u u'} (h : Rel W W' e r P u u') (h1 : u' ∉ W'.seamFlags) : Rel W W' e r P (across M.1.val 1 u) (across M'.1.val 1 u') := by
  obtain ⟨x, x', hx, h2⟩ := off_pair hb H hS h (.inr h1)
  exact pair_off hb H hS hx ((H.pars x x' hx).flip h2)

theorem rel_seam {u u'} (h : Rel W W' e r P u u') (h1 : u' ∉ W'.seamFlags) : Rel W W' e r P (seam M u) (seam M' u') := by
  obtain ⟨x, x', hx, h2⟩ := off_pair hb H hS h (.inr h1)
  exact pair_off hb H hS hx ((H.pars x x' hx).seam h2)

theorem rel_sim {u u'} (h : Rel W W' e r P u u') (h1 : u' ∉ W'.seamFlags) : Sim M M' u u' := by
  obtain ⟨x, x', hx, h2⟩ := off_pair hb H hS h (.inr h1)
  exact (H.pars x x' hx).sim h2
end Same

/-- Omitted near flags off the step of the aperture. -/
theorem gap_off (hk' : W'.Ok e r P) (hb : Big e r P) {u'} (h : W'.Gap e r P u') (h1 : u' ∉ W'.seamFlags) :
    ∃ x, W'.base - innerCut e r ≤ x ∧ x < W'.base + innerCut e r ∧ Own (W'.main.state x) (W'.main.state (x+1)) u' := by
  have lg := hk'.long
  have hh := hb.helper2
  rcases gap_own hk' hb h with h2 | ⟨y, h2, h3⟩ | ⟨i, b, -, h3⟩
  · exact h2
  · exact (h1 (inner_seam hk' hb (by omega) h3).1).elim
  · exact (h1 (ring_seam hk' h3).1).elim

theorem gap_link (hk' : W'.Ok e r P) (hb : Big e r P) {u'} (h : W'.Gap e r P u') (h1 : u' ∉ W'.seamFlags) : W'.Gap e r P (across M'.1.val 1 u') := by
  obtain ⟨x, h2, h3, h4⟩ := gap_off hk' hb h h1
  have w := mainW hk'
  have c := hk'.cuts
  have io := hb.io₂
  exact own_gap hk' hb h2 h3 (own_link (w.geo x (by omega)) (w.geo (x+1) (by omega)) h4)

variable (hs : 0 ≤ (e.regime.separation : ℝ)*P)
include hb H hS hs

/-- Across a base off the step of the aperture. -/
theorem base_step {u' : Flag n'} (hu : u' ∉ W'.seamFlags) (hd : bs M' u' ∈ range W'.disk.dart) {p} (hp : barycentric p (bi M' u') = 0) :
    (∃ u, Rel W W' e r P u u' ∧ Rel W W' e r P (across M.1.val (bi M' u') u) (across M'.1.val (bi M' u') u')) ∨
    ((W'.Gap e r P u' ∨ ∃ u, Rel W W' e r P u u' ∧ flagInclusion M.1.val u p ∈ W.near e r P) ∧ (W'.Gap e r P (across M'.1.val (bi M' u') u') ∨ ∃ w, Rel W W' e r P w (across M'.1.val (bi M' u') u')) ∧
      ∀ w, Rel W W' e r P w (across M'.1.val (bi M' u') u') → flagInclusion M.1.val w p ∈ W.near e r P) ∨
    ((Out W W' e r P u' ∨ ∃ u, Rel W W' e r P u u' ∧ flagInclusion M.1.val u p ∈ W.far e r P) ∧ (Out W W' e r P (across M'.1.val (bi M' u') u') ∨ ∃ w, Rel W W' e r P w (across M'.1.val (bi M' u') u')) ∧
      ∀ w, Rel W W' e r P w (across M'.1.val (bi M' u') u') → flagInclusion M.1.val w p ∈ W.far e r P) := by
  have hfl : bs M' (across M'.1.val (bi M' u') u') = tutteFlip M' (bs M' u') := other_eq u'
  have hbi := bi_across (M' := M') u'
  have pt : ∀ {A : Set (FlagSphere M.1.val)} {t v'}, Sim M M' t v' → bi M' v' = bi M' u' → tutteSideTrace M (bs M t) ⊆ A → flagInclusion M.1.val t p ∈ A := fun h1 h2 h3 =>
    h3 (on_base (by rw [bi_sim h1, h2]; exact hp))
  rcases main_edge hb H hs hu hd with ⟨s, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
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

theorem match_off : MatchOn W W' e r P (W.seamFlags)ᶜ (W'.seamFlags)ᶜ := by
  have w := mainW tw.ok
  have w' := mainW tw.ok'
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have hA := step_out tw.ok
  have dsk : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {x}, x ≤ W.trace.steps.length → ∀ {t : Flag n}, .inl t ∈ range (W.main.state x).dart → t ∈ W.disk.flags := by
    intro n M W hk x hx t h
    have := (mainW hk).nest (Nat.zero_le x) hx h
    rw [main0 hk] at this
    exact (inl_flags hk.geo).2 this
  have inn : ∀ {u u'}, u' ∉ W'.seamFlags → Rel W W' e r P u u' → u ∈ W.disk.flags ∧ u' ∈ W'.disk.flags := by
    intro u u' h1 h2
    obtain ⟨x, x', hx, h3⟩ := rel_main tw.ok tw.ok' (twin_nums hb tw) h2 (.inr h1)
    obtain ⟨p1, p2, -⟩ := main_pair tw hb hx
    obtain ⟨o1, o2, -⟩ := main_flag tw hb hx h3
    exact ⟨dsk tw.ok p1.le o1.1, dsk tw.ok' p2.le o2.1⟩
  have gin : ∀ {u'}, u' ∉ W'.seamFlags → W'.Gap e r P u' → u' ∈ W'.disk.flags := by
    intro u' h1 h2
    obtain ⟨x, h3, h4, h5⟩ := gap_off tw.ok' hb h2 h1
    exact dsk tw.ok' (by omega) h5.1
  have base_mem : ∀ {u'}, u' ∈ W'.disk.flags → bs M' u' ∈ range W'.disk.dart := fun h => (has_seam tw.ok'.geo ((inl_flags tw.ok'.geo).1 h)).2
  refine ⟨?_, fun {u v u'} _ h1 h2 => rel_left tw hb h1 h2, fun {u u'} h1 h2 => (rel_sim hb H hS h2 h1).1, fun {u u'} h1 h2 => inn h1 h2, fun {u'} h1 h2 => gin h1 h2,
    fun {u u'} _ h2 => rel_gap tw hb h2, ?_, ?_, ?_, ?_⟩
  · intro u u' v' h1 h2 h3
    obtain ⟨x, x', hx, h4⟩ := off_pair hb H hS h2 (.inl h1)
    obtain ⟨y, y', hy, h5⟩ := off_pair hb H hS h3 (.inl h1)
    have m1 := (H.pars x x' hx).mem h4
    have m2 := (H.pars y y' hy).mem h5
    have := w.own_unique (main_pair tw hb hx).1 (main_pair tw hb hy).1 ⟨m1.1, m1.2.2.1⟩ ⟨m2.1, m2.2.2.1⟩
    subst this
    exact Sum.inl.inj ((H.pars x x' hx).right h4 h5)
  · intro u hu
    by_cases h1 : .inl u ∈ range (W.main.state 0).dart
    · rcases Walk.owner (S := W.main.state) (Nat.zero_le _) (le_refl W.trace.steps.length) h1 with ⟨x, -, hx, h2⟩ | h2
      · have hne : x ≠ W.step := by
          rintro rfl; exact hu ((seam_iff tw.ok).2 (.inl ⟨hx, h2⟩))
        have pc := own_piece (w.geo x hx.le) (w.step x hx) h2
        by_cases hg : W.base - innerCut e r ≤ x ∧ x < W.base + innerCut e r
        · exact .inl (inter_subset_left.trans (pc.trans ((near_step hg.1 hg.2).trans (subset_fat _ _))))
        by_cases ho : x < W.base - outerCut e r false ∨ W.base + outerCut e r true ≤ x
        · exact .inr (.inl (inter_subset_left.trans (pc.trans ((far_step (far_mem hx ho hne)).trans (subset_fat _ _)))))
        right; right
        obtain ⟨x', hx'⟩ : ∃ x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' := by
          rcases lt_or_ge x (W.base - innerCut e r) with h4 | h4
          · exact ⟨_, .inl ⟨x - (W.base - outerCut e r false), by omega, by omega, rfl⟩⟩
          · exact ⟨_, .inr ⟨x - (W.base + innerCut e r), by omega, by omega, rfl⟩⟩
        obtain ⟨s', hs'⟩ := (H.pars x x' hx').total h2.1 h2.2
        rcases (H.pars x x' hx').kind hs' with ⟨t, u', e1, rfl⟩ | ⟨_, _, e1, -⟩
        · cases e1; exact ⟨u', pair_off hb H hS hx' hs'⟩
        · cases e1
      · have hA' : W.step ≠ W.trace.steps.length := fun h => hu ((seam_iff tw.ok).2 (.inr ⟨h, h2⟩))
        refine .inr (.inl (inter_subset_left.trans (((flag_cell ((inl_flags (w.geo _ le_rfl)).2 h2)).trans ?_).trans (subset_fat _ _))))
        rw [← last_state tw.ok]; exact far_last hA'
    · rw [main0 tw.ok] at h1
      have p0 := w.per 0 (Nat.zero_le _)
      have pos : 0 < W.disk.filling.1 := by
        have := (step_facts (w.geo 0 (Nat.zero_le _)) (w.step 0 (by omega))).1.pos
        rwa [main0 tw.ok] at this
      exact .inr (.inl (inter_subset_left.trans ((flag_outside tw.ok.geo pos h1).trans (far_rim.trans (subset_fat _ _)))))
  · intro u' p i hu hg hp hc
    have hu : u' ∉ W'.seamFlags := hu
    have same : ∀ {v'}, W'.Gap e r P v' → ¬ Out W W' e r P v' ∧ ∀ w, Rel W W' e r P w v' → flagInclusion M.1.val w p ∈ Near W e r P := fun h =>
      ⟨fun h1 => h1.1 h, fun w hw => (rel_gap tw hb hw h).elim⟩
    by_cases h1 : i = 1
    · subst h1; exact same (gap_link tw.ok' hb hg hu)
    by_cases h2 : i = bi M' u'
    swap
    · rw [seam_eq h1 h2]; exact same (gap_seam tw hb hg)
    subst h2
    rcases base_step hb H hS hs hu (base_mem (gin hu hg)) hp with ⟨u, h3, -⟩ | ⟨-, h3, h4⟩ | ⟨h3, -, -⟩
    · exact (rel_gap tw hb h3 hg).elim
    · exact ⟨fun ho => h3.elim ho.1 fun h => ho.2 h, fun w hw => subset_fat _ _ (h4 w hw)⟩
    · rcases h3 with h3 | ⟨u, h3, -⟩
      exacts [(h3.1 hg).elim, (rel_gap tw hb h3 hg).elim]
  · intro u' p i hu ho hp hc
    have hu : u' ∉ W'.seamFlags := hu
    have back : ∀ {v'}, v' ∉ W'.seamFlags → (W'.Gap e r P v' → W'.Gap e r P u') → (∀ w, Rel W W' e r P w v' → ∃ u, Rel W W' e r P u u') →
        ¬ W'.Gap e r P v' ∧ ∀ w, Rel W W' e r P w v' → flagInclusion M.1.val w p ∈ Far W e r P := fun _ h2 h3 =>
      ⟨fun h => ho.1 (h2 h), fun w hw => (ho.2 (h3 w hw)).elim⟩
    by_cases h1 : i = 1
    · subst h1
      have h2 := (seam_closed tw.ok' hu).2
      refine back h2 (fun h => ?_) fun w hw => ⟨across M.1.val 1 w, ?_⟩
      · have := gap_link tw.ok' hb h h2
        rwa [P70.across_involutive] at this
      · have := rel_link hb H hS hw h2
        rwa [P70.across_involutive] at this
    by_cases h2 : i = bi M' u'
    swap
    · rw [seam_eq h1 h2]
      have h2 := (seam_closed tw.ok' hu).1
      refine back h2 (fun h => ?_) fun w hw => ⟨seam M w, ?_⟩
      · have := gap_seam tw hb h
        rwa [P70.seam_involutive] at this
      · have := rel_seam hb H hS hw h2
        rwa [P70.seam_involutive] at this
    subst h2
    by_cases hd : bs M' u' ∈ range W'.disk.dart
    · rcases base_step hb H hS hs hu hd hp with ⟨u, h3, -⟩ | ⟨h3, -, -⟩ | ⟨-, h3, h4⟩
      · exact (ho.2 ⟨u, h3⟩).elim
      · rcases h3 with h3 | ⟨u, h3, -⟩
        exacts [(ho.1 h3).elim, (ho.2 ⟨u, h3⟩).elim]
      · exact ⟨fun hg => h3.elim (fun h => h.1 hg) fun ⟨w, hw⟩ => rel_gap tw hb hw hg, fun w hw => subset_fat _ _ (h4 w hw)⟩
    · have h3 : .inl (across M'.1.val (bi M' u') u') ∉ range W'.disk.dart := fun h => hd (by
        have h4 := mem_flip tw.ok'.geo (has_seam tw.ok'.geo h).2
        rwa [other_eq u', P70.tutteFlip_involutive] at h4)
      have h4 : Out W W' e r P _ := out_disk tw.ok' hb h3
      exact ⟨h4.1, fun w hw => (h4.2 ⟨w, hw⟩).elim⟩
  · intro u u' p i hu h hp hc
    have hu : u' ∉ W'.seamFlags := hu
    by_cases h1 : i = 1
    · subst h1; exact .inl (rel_link hb H hS h hu)
    have hbi := bi_sim (rel_sim hb H hS h hu)
    by_cases h2 : i = bi M' u'
    swap
    · rw [seam_eq h1 h2, seam_eq h1 (hbi ▸ h2)]; exact .inl (rel_seam hb H hS h hu)
    subst h2
    rcases base_step hb H hS hs hu (base_mem (inn hu h).2) hp with ⟨v, h3, h4⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4, h5⟩
    · cases rel_left tw hb h h3; exact .inl h4
    · rcases h3 with h3 | ⟨v, h3, h6⟩
      · exact (rel_gap tw hb h h3).elim
      · cases rel_left tw hb h h3
        exact .inr (.inl ⟨subset_fat _ _ h6, fun ho => h4.elim ho.1 fun h => ho.2 h, fun w hw => subset_fat _ _ (h5 w hw)⟩)
    · rcases h3 with h3 | ⟨v, h3, h6⟩
      · exact (h3.2 ⟨u, h⟩).elim
      · cases rel_left tw hb h h3
        exact .inr (.inr ⟨subset_fat _ _ h6, fun hg => h4.elim (fun h => h.1 hg) fun ⟨w, hw⟩ => rel_gap tw hb hw hg, fun w hw => subset_fat _ _ (h5 w hw)⟩)

end CriticalFK.P1927
