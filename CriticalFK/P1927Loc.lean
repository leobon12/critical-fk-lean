import CriticalFK.P1927Sides

/-! P1927: the place of a named pair; a name determines the flag, for all flags of the second stage. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

/-- The place of a chunk name. -/
def spot (W : Stage M) (e : PassageCase) (P : ℝ) (c : Bool) (k : ℕ) : ℕ := basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c) + 1 + k

section Loc
variable (tw : Twins W W' e r P R) (hb : Big e r P)
include tw hb

theorem rel_loc {u : Flag n} {u' : Flag n'} (h : Rel W W' e r P u u') :
    (∃ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' ∧
      StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) u u') ∨
    (∃ y, Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y ∧
      StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (stp W.run y) u u') ∨
    ∃ c k b, spot W' e P c k < basePos (W'.trace.seam W'.step (W'.label e)).1 (W'.corner e P c + (seamFar e P - seamNear e P + 1)) ∧
      W.Seam e (spot W e P c k) b u ∧ W'.Seam e (spot W' e P c k) b u' := by
  have c1 := tw.ok.cuts
  have c1' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  obtain ⟨a, ha, ha'⟩ := h
  have key : ∀ (j : Fin 3) (k : ℕ), k < count e r j → StepRel ((W.drawn j).state (W.first e r j + k)) ((W.drawn j).child (W.first e r j + k)) ((W'.drawn j).state (W'.first e r j + k))
      ((W'.drawn j).child (W'.first e r j + k)) (stp (W.drawn j).trace (W.first e r j + k)) u u' →
      (∃ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' ∧
        StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) u u') ∨
      (∃ y, Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y ∧
        StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (stp W.run y) u u') := by
    intro j k hj h1
    fin_cases j
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inl ⟨_, _, .inl ⟨k, hj, rfl, rfl⟩, h1⟩
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inl ⟨_, _, .inr ⟨k, hj, by omega, by omega⟩, h1⟩
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inr ⟨_, .inr ⟨k, hj, by omega, by omega⟩, h1⟩
  rcases a with ⟨j, k, m⟩ | ⟨j, k, i, b⟩ | ⟨c, k, b⟩
  · exact (key j k ha.1 (.inl ⟨m, ha.2, ha'.2⟩)).imp_right .inl
  · obtain ⟨h1, side, runs, h6, h2⟩ := ha
    obtain ⟨-, side', runs', h6', h2'⟩ := ha'
    rw [reads_steps tw h1, h6] at h6'
    cases h6'
    exact (key j k h1 (.inr ⟨side, runs, i, b, (stp_map h6).1, h2, h2'⟩)).imp_right .inl
  · exact .inr (.inr ⟨c, k, b, ha'.1, ha.2, ha'.2⟩)

omit hb in
theorem seam_fn {i b} {u v : Flag n} (h : W.Seam e i b u) (h' : W.Seam e i b v) : u = v := by
  obtain ⟨-, side, runs, h1, h2⟩ := h
  obtain ⟨-, side', runs', h1', h2'⟩ := h'
  rw [h1] at h1'; cases h1'
  have w := mainW tw.ok
  obtain ⟨h3, h4⟩ := stp_map h1
  have st := w.step _ h4
  rw [h3] at st
  exact ring_fn (w.geo _ h4.le) st h2 h2'

/-- Data of a main pair. -/
theorem main_pair {x x' : ℕ} (hx : Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x') :
    x < W.trace.steps.length ∧ x' < W'.trace.steps.length ∧ x ≠ W.step ∧ x' ≠ W'.step ∧ (W'.base - outerCut e r false ≤ x' ∧ x' < W'.base - innerCut e r ∨ W'.base + innerCut e r ≤ x' ∧ x' < W'.base + outerCut e r true) ∧
    EmbeddedStep (W'.main.state x') (stp W.trace x) (W'.main.child x') (W'.main.state (x'+1)) := by
  have c1 := tw.ok.cuts
  have c1' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have hA := step_out tw.ok
  have hA' := step_out tw.ok'
  have hl : x' < W'.trace.steps.length := by rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega
  refine ⟨?_, hl, ?_, ?_, ?_, ?_⟩
  any_goals rcases hx with ⟨i, hi, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ <;> omega
  have := (mainW tw.ok').step x' hl
  rwa [(main_eq tw hb x x' hx).1] at this

theorem inner_pair {y : ℕ} (hx : Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y) :
    y < W.run.steps.length ∧ y < W'.run.steps.length ∧ helperInner e r ≤ y ∧ y < helperOuterCut e r ∧
    EmbeddedStep (W'.inner.state y) (stp W.run y) (W'.inner.child y) (W'.inner.state (y+1)) := by
  have c := tw.ok.long
  have c' := tw.ok'.long
  have hl : helperInner e r ≤ y ∧ y < helperOuterCut e r := by rcases hx with ⟨i, hi, -, -⟩ | ⟨i, hi, h, -⟩ <;> omega
  refine ⟨by omega, by omega, hl.1, hl.2, ?_⟩
  have := (innerW tw.ok').step y (by omega)
  rwa [(inner_eq tw y y hx).1] at this

theorem main_flag {x x' : ℕ} (hx : Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x')
    {u u'} (h : StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) u u') :
    Own (W.main.state x) (W.main.state (x+1)) u ∧ Own (W'.main.state x') (W'.main.state (x'+1)) u' ∧ u ∉ W.seamFlags ∧ u' ∉ W'.seamFlags := by
  obtain ⟨p1, p2, p3, p4, -, p5⟩ := main_pair tw hb hx
  have w := mainW tw.ok
  have w' := mainW tw.ok'
  have := step_own (w.geo x p1.le) (w'.geo x' p2.le) (w.step x p1) p5 h
  exact ⟨this.1, this.2, own_not_seam tw.ok p1 p3 this.1, own_not_seam tw.ok' p2 p4 this.2⟩

theorem inner_flag {y : ℕ} (hx : Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y)
    {u u'} (h : StepRel (W.inner.state y) (W.inner.child y) (W'.inner.state y) (W'.inner.child y) (stp W.run y) u u') :
    Own (W'.inner.state y) (W'.inner.state (y+1)) u' ∧ u' ∈ W'.seamFlags ∧ .inl u' ∈ range W'.used.dart := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := inner_pair tw hb hx
  have w := innerW tw.ok
  have w' := innerW tw.ok'
  have := (step_own (w.geo y p1.le) (w'.geo y p2.le) (w.step y p1) p5 h).2
  have q := inner_seam tw.ok' hb p4 this
  exact ⟨this, q.1, q.2.2⟩

/-- The two chunks and the middle do not overlap. -/
theorem spot_sep {c k} (hp : e.kind = .positive) (h : spot W' e P c k < basePos (W'.trace.seam W'.step (W'.label e)).1 (W'.corner e P c + (seamFar e P - seamNear e P + 1))) :
    if c then basePos (W'.trace.seam W'.step (W'.label e)).1 ((W'.trace.seam W'.step (W'.label e)).2 + seamNear e P) < spot W' e P c k
      else spot W' e P c k < basePos (W'.trace.seam W'.step (W'.label e)).1 ((W'.trace.seam W'.step (W'.label e)).2 - seamNear e P + 1) := by
  obtain ⟨l, g, D⟩ := ring_data tw.ok' hb hp
  have d1 := D.room
  have hn := hb.near
  unfold spot Stage.corner at *
  rw [D.seam] at h ⊢
  dsimp only at h ⊢
  cases c
  · simp only [Bool.false_eq_true, ite_false] at h ⊢
    rwa [show g - seamFar e P + (seamFar e P - seamNear e P + 1) = g - seamNear e P + 1 by omega] at h
  · simp only [ite_true]; omega

theorem rel_left {u v : Flag n} {u' : Flag n'} (h1 : Rel W W' e r P u u') (h2 : Rel W W' e r P v u') : u = v := by
  have w := mainW tw.ok
  have w' := mainW tw.ok'
  have z := innerW tw.ok
  have z' := innerW tw.ok'
  rcases rel_loc tw hb h1 with ⟨x, x', hx, h3⟩ | ⟨y, hy, h3⟩ | ⟨c, k, b, h3, h4, h5⟩ <;> rcases rel_loc tw hb h2 with ⟨x₂, x₂', hx₂, h3'⟩ | ⟨y₂, hy₂, h3'⟩ | ⟨c', k', b', h3', h4', h5'⟩
  · obtain ⟨p1, p2, -, -, -, p5⟩ := main_pair tw hb hx
    obtain ⟨-, p2', -⟩ := main_pair tw hb hx₂
    have e := w'.own_unique p2 p2' (main_flag tw hb hx h3).2.1 (main_flag tw hb hx₂ h3').2.1
    subst e
    have e := (Two.ret_iff hx hx₂).2 rfl
    subst e
    exact step_left (w.geo x p1.le) (w'.geo x' p2.le) (w.step x p1) p5 (main_eq tw hb x x' hx).2 h3 h3'
  · exact ((main_flag tw hb hx h3).2.2.2 (inner_flag tw hb hy₂ h3').2.1).elim
  · exact ((main_flag tw hb hx h3).2.2.2 (ring_seam tw.ok' h5').1).elim
  · exact ((main_flag tw hb hx₂ h3').2.2.2 (inner_flag tw hb hy h3).2.1).elim
  · obtain ⟨p1, p2, -, -, p5⟩ := inner_pair tw hb hy
    obtain ⟨-, p2', -⟩ := inner_pair tw hb hy₂
    have e := z'.own_unique p2 p2' (inner_flag tw hb hy h3).1 (inner_flag tw hb hy₂ h3').1
    subst e
    exact step_left (z.geo y p1.le) (z'.geo y p2.le) (z.step y p1) p5 (inner_eq tw y y hy).2 h3 h3'
  · exact ((ring_seam tw.ok' h5').2 (inner_flag tw hb hy h3).2.2).elim
  · exact ((main_flag tw hb hx₂ h3').2.2.2 (ring_seam tw.ok' h5).1).elim
  · exact ((ring_seam tw.ok' h5).2 (inner_flag tw hb hy₂ h3').2.2).elim
  · obtain ⟨e1, rfl⟩ := seam_place tw.ok' hb h5 h5'
    have hp := h5.1
    have s1 := spot_sep tw hb hp h3
    have s2 := spot_sep tw hb hp h3'
    have hn := hb.near
    have mid := basePos_le (l := (W'.trace.seam W'.step (W'.label e)).1) (m := (W'.trace.seam W'.step (W'.label e)).2 - seamNear e P + 1)
      (m' := (W'.trace.seam W'.step (W'.label e)).2 + seamNear e P) (by have := hb.small; have := hb.osc0; have := hb.dsp0; omega)
    have hc : c = c' := by
      cases c <;> cases c' <;> simp only [Bool.false_eq_true, ite_false, ite_true] at s1 s2 <;> first | rfl | (exfalso; omega)
    subst hc
    have : k = k' := by unfold spot at e1; omega
    subst this
    exact seam_fn tw h4 h4'

theorem rel_gap {u : Flag n} {u' : Flag n'} (h1 : Rel W W' e r P u u') : ¬ W'.Gap e r P u' := by
  intro h2
  have w' := mainW tw.ok'
  have z' := innerW tw.ok'
  have c1' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have hA' := step_out tw.ok'
  have lg := tw.ok'.long
  have hh := hb.helper2
  rcases rel_loc tw hb h1 with ⟨x, x', hx, h3⟩ | ⟨y, hy, h3⟩ | ⟨c, k, b, h3, h4, h5⟩ <;> rcases gap_own tw.ok' hb h2 with ⟨x₂, h6, h7, h8⟩ | ⟨y₂, h6, h8⟩ | ⟨i, b', h6, h8⟩
  · obtain ⟨-, p2, -, -, p4, -⟩ := main_pair tw hb hx
    have := w'.own_unique p2 (by omega) (main_flag tw hb hx h3).2.1 h8; omega
  · exact (main_flag tw hb hx h3).2.2.2 (inner_seam tw.ok' hb (by omega) h8).1
  · exact (main_flag tw hb hx h3).2.2.2 (ring_seam tw.ok' h8).1
  · exact own_not_seam tw.ok' (by omega) (by omega) h8 (inner_flag tw hb hy h3).2.1
  · obtain ⟨-, p2, p3, p4, -⟩ := inner_pair tw hb hy
    have := z'.own_unique p2 (by omega) (inner_flag tw hb hy h3).1 h8; omega
  · exact (ring_seam tw.ok' h8).2 (inner_flag tw hb hy h3).2.2
  · exact own_not_seam tw.ok' (by omega) (by omega) h8 (ring_seam tw.ok' h5).1
  · exact (ring_seam tw.ok' h5).2 (inner_seam tw.ok' hb (by omega) h8).2.2
  · have s1 := spot_sep tw hb h5.1 h3
    have e1 := (seam_place tw.ok' hb h5 h8).1
    unfold Middle at h6
    cases c <;> simp only [Bool.false_eq_true, ite_false, ite_true] at s1 <;> omega

theorem gap_seam {u' : Flag n'} (h : W'.Gap e r P u') : W'.Gap e r P (seam M' u') := by
  have w' := mainW tw.ok'
  have z' := innerW tw.ok'
  have c1' := tw.ok'.cuts
  have io₂ := hb.io₂
  have lg := tw.ok'.long
  have hh := hb.helper2
  rcases gap_own tw.ok' hb h with ⟨x₂, h6, h7, h8⟩ | ⟨y₂, h6, h8⟩ | ⟨i, b', h6, h8⟩
  · exact own_gap tw.ok' hb h6 h7 (own_seam (w'.geo _ (by omega)) (w'.geo (x₂+1) (by omega)) h8)
  · exact inner_gap tw.ok' hb h6 (own_seam (z'.geo _ (by omega)) (z'.geo (y₂+1) (by omega)) h8)
  · obtain ⟨l, g, D⟩ := ring_data tw.ok' hb h8.1
    exact .inr (.inr ⟨i, _, h6.1, h6.2, D.sm _ _ _ h8⟩)

/-- What a class says of a flag over the edge. -/
theorem cls_near {A : Set (FlagSphere M.1.val)} {v' : Flag n'} (h : Cls A (RelS W W' e r P) (W'.Gap e r P) (bs M' v')) :
    W'.Gap e r P v' ∨ ∃ t, Rel W W' e r P t v' ∧ Sim M M' t v' ∧ tutteSideTrace M (bs M t) ⊆ A := by
  rcases h with ⟨t', h1, h2⟩ | ⟨s, ⟨t, t', h1, rfl, h2⟩, h3⟩
  · rcases same_tri h1 with rfl | rfl
    exacts [.inl h2, .inl (gap_seam tw hb h2)]
  · rcases same_tri h2 with rfl | rfl
    · exact .inr ⟨t, h1.1, h1.2.2, h3⟩
    · refine .inr ⟨_, h1.sm.1, h1.sm.2.2, ?_⟩
      rwa [show bs M (seam M t) = bs M t from congrArg Sum.inr (P70.triangleOf_seam M t)]

omit tw hb in
theorem cls_far {A : Set (FlagSphere M.1.val)} {v' : Flag n'} (h : Cls A (RelS W W' e r P) (OutS W W' e r P) (bs M' v')) :
    Out W W' e r P v' ∨ ∃ t, Rel W W' e r P t v' ∧ Sim M M' t v' ∧ tutteSideTrace M (bs M t) ⊆ A := by
  rcases h with ⟨t', h1, h2⟩ | ⟨s, ⟨t, t', h1, rfl, h2⟩, h3⟩
  · rcases same_tri h1 with rfl | rfl
    exacts [.inl h2.1, .inl h2.2]
  · rcases same_tri h2 with rfl | rfl
    · exact .inr ⟨t, h1.1, h1.2.2, h3⟩
    · refine .inr ⟨_, h1.sm.1, h1.sm.2.2, ?_⟩
      rwa [show bs M (seam M t) = bs M t from congrArg Sum.inr (P70.triangleOf_seam M t)]
end Loc

end CriticalFK.P1927
