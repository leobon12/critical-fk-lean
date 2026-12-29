import CriticalFK.P1927Tail
import CriticalFK.P1927Loc

/-! P1927: the class of every edge over a flag off the step of the aperture. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}
  (hb : Big e r P) {tw : Twins W W' e r P R} {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S)
include hb H

/-- An edge which is used in a far step. -/
theorem side_far {y : ℕ} (hy : y < W'.trace.steps.length) (hne : y ≠ W'.step) (hy2 : y < W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ y) {q}
    (h1 : .inr q ∈ range (W'.main.state y).dart) (h2 : .inr q ∉ range (W'.main.state (y+1)).dart) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
  have w := mainW tw.ok'
  have c := tw.ok'.cuts
  have bg := hb.far
  have bn := hb.near
  rcases behind (w.geo y hy.le) (w.geo (y+1) hy) h1 h2 with ⟨t, h3, h4⟩ | ⟨j, hj, h3⟩
  · exact .inl ⟨t, h3, outs_main tw.ok' hb hy hne hy2 h4⟩
  -- a label of the window stays
  have stay : ext e P < W'.trace.height y - W'.label e ∧ ext e P < W'.label e - W'.trace.floor y → ext e P < W'.trace.height (y+1) - W'.label e ∧ ext e P < W'.label e - W'.trace.floor (y+1) →
      W'.trace.height y - j < W'.label e - seamFar e P - 1 ∨ W'.label e + seamFar e P ≤ W'.trace.height y - j := fun a b => by
    by_contra h4
    exact h2 (w.stays hy h3 (by omega) (by omega))
  rcases tw.ok'.kind with hp | hp
  · obtain ⟨p, -⟩ := tw.ok'.past hp
    have clr : ∀ x, W'.step < x → x ≤ W'.base - outerCut e r false → ext e P < W'.trace.height x - W'.label e ∧ ext e P < W'.label e - W'.trace.floor x := fun x h3 h4 =>
      have cl := tw.ok'.clear x (fun _ => ⟨h3, h4⟩) (fun h => by rw [hp] at h; cases h)
      ⟨to_int cl.1, to_int cl.2⟩
    rcases hy2 with h4 | h4
    · rcases lt_or_ge W'.step y with h5 | h5
      · refine .inl (out_after_ring tw.ok' hb hp h5 h4.le hj h3 ?_)
        have := stay (clr y h5 h4.le) (clr (y+1) (by omega) h4)
        omega
      · exact .inl (out_before tw.ok' hb h4.le h5 hj h3)
    · exact after_ring hb H hp h4 hy.le hj h3
  · obtain ⟨p, p', -⟩ := tw.ok'.future hp
    have clr : ∀ x, W'.base + outerCut e r true ≤ x → x ≤ W'.step → ext e P < W'.trace.height x - W'.label e ∧ ext e P < W'.label e - W'.trace.floor x := fun x h3 h4 =>
      have cl := tw.ok'.clear x (fun h => by rw [hp] at h; cases h) (fun _ => ⟨h3, h4⟩)
      ⟨to_int cl.1, to_int cl.2⟩
    rcases hy2 with h4 | h4
    · exact .inl (out_before tw.ok' hb h4.le (by omega) hj h3)
    · rcases lt_or_ge W'.step y with h5 | h5
      · exact after_loss hb H hp h5 hy.le hj h3
      · exact before_loss hb H hp h4 h5 hj h3 (stay (clr y h4 h5) (clr (y+1) (by omega) (by omega)))

theorem last_far (hA : W'.step < W'.trace.steps.length) {q} (h1 : .inr q ∈ range (W'.main.state W'.trace.steps.length).dart) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
  have w := mainW tw.ok'
  have c := tw.ok'.cuts
  rcases behind_last (w.geo _ le_rfl) h1 with ⟨t, h3, h4⟩ | ⟨j, hj, h3⟩
  · exact .inl ⟨t, h3, outs_last tw.ok' hb hA h4⟩
  · rcases tw.ok'.kind with hp | hp
    · exact after_ring hb H hp c.2.le le_rfl hj h3
    · exact after_loss hb H hp hA le_rfl hj h3

variable (hs : 0 ≤ (e.regime.separation : ℝ)*P)
include hs

/-- **Every edge of the second disk over a flag off the step of the aperture.** -/
theorem main_edge {u' : Flag n'} (hu : u' ∉ W'.seamFlags) (hd : bs M' u' ∈ range W'.disk.dart) :
    Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) (bs M' u') := by
  have w := mainW tw.ok'
  have c := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have usedE : e.kind = .negative → bs M' u' ∈ range W'.used.dart → Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) (bs M' u') := by
    intro hp h1
    have N := inner_nums hb hs hp tw
    obtain ⟨S₂, I⟩ := inner_duo hb H hp N
    exact used_edge hb H hp N I h1
  have fl : ∀ x ≤ W'.trace.steps.length, ∀ {s}, s ∈ range (W'.main.state x).dart → tutteFlip M' s ∈ range (W'.main.state x).dart := fun x hx _ h => mem_flip (w.geo x hx) h
  obtain ⟨p', hp'⟩ : ∃ p', tutteFlip M' (bs M' u') = .inr p' := ⟨_, rfl⟩
  have hsm : seam M' u' ∉ W'.seamFlags := by
    intro h
    apply hu
    rw [seam_iff tw.ok'] at h ⊢
    refine h.imp (fun h => ⟨h.1, ?_⟩) (fun h => ⟨h.1, ?_⟩)
    · have := own_seam (w.geo _ h.1.le) (w.geo (W'.step+1) h.1) h.2
      rwa [P70.seam_involutive] at this
    · have := (has_seam (w.geo _ le_rfl) h.2).1
      rwa [P70.seam_involutive] at this
  rw [← main0 tw.ok'] at hd
  rcases Walk.ownerB (S := W'.main.state) (Nat.zero_le _) (le_refl W'.trace.steps.length) hd with ⟨y, -, hy, h1, h2⟩ | h1
  · have h1' := fl y hy.le h1
    have h2' : tutteFlip M' (bs M' u') ∉ range (W'.main.state (y+1)).dart := fun h => h2 (by have := fl (y+1) hy h; rwa [P70.tutteFlip_involutive] at this)
    by_cases hg : W'.base - outerCut e r false ≤ y ∧ y < W'.base + outerCut e r true
    · exact H.edge hg.1 (by omega) h1 h2
    by_cases hA : y = W'.step
    swap
    · rw [hp'] at h1' h2'
      exact .inr (.inr ⟨side_far hb H hy hA (by omega) h1 h2, hp' ▸ side_far hb H hy hA (by omega) h1' h2'⟩)
    subst hA
    have g := w.geo _ hy.le
    -- a slot of the polygon
    obtain ⟨j, hj, h3⟩ : ∃ j < (W'.main.state W'.step).filling.1, sd (W'.main.state W'.step) j = some (bs M' u') := by
      rcases behind g (w.geo (W'.step+1) hy) h1 h2 with ⟨t, h3, h4⟩ | h3
      · exfalso
        have h5 : t ∈ W'.seamFlags := (seam_iff tw.ok').2 (.inl ⟨hy, h4⟩)
        rcases same_tri h3.symm with rfl | rfl
        exacts [hu h5, hsm h5]
      · exact h3
    rcases tw.ok'.kind with hp | hp
    · obtain ⟨l, g', D⟩ := ring_data tw.ok' hb hp
      obtain ⟨p, -⟩ := tw.ok'.past hp
      have h0 : j = 0 := by
        by_contra h0
        exact h2 (D.root.2 j hj (by omega) _ h3)
      subst h0
      obtain ⟨b, t, h4, h5⟩ := D.root.1 _ h3
      have d1 := D.room
      have d2 := D.room'
      exact .inr (.inr ⟨.inl (out_before tw.ok' hb (by omega) le_rfl hj h3), .inl ⟨t, h5, outs_place tw.ok' hb D h4 (by omega) (.inl (by omega))⟩⟩)
    · by_cases h4 : bs M' u' ∈ range W'.used.dart
      · exact usedE hp h4
      · have gU := used_geo tw.ok'
        have h4' : tutteFlip M' (bs M' u') ∉ range W'.used.dart := fun h => h4 (by have := mem_flip gU h; rwa [P70.tutteFlip_involutive] at this)
        have D := used_data tw.ok' hb hp
        obtain ⟨p, -⟩ := tw.ok'.future hp
        have side : ∀ {q}, .inr q ∈ range (W'.main.state W'.step).dart → .inr q ∉ range (W'.main.state (W'.step+1)).dart → .inr q ∉ range W'.used.dart →
            Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
          intro q a1 a2 a3
          obtain ⟨i, a4, a5, a6⟩ := D.root hy q a1 a2 a3
          exact before_loss hb H hp p le_rfl a4 a5 (by omega)
        rw [hp'] at h1' h2' h4'
        exact .inr (.inr ⟨side h1 h2 h4, hp' ▸ side h1' h2' h4'⟩)
  · rcases Nat.lt_or_eq_of_le (step_le tw.ok') with hA | hA
    · have h1' := fl _ le_rfl h1
      rw [hp'] at h1'
      exact .inr (.inr ⟨last_far hb H hA h1, hp' ▸ last_far hb H hA h1'⟩)
    · have hp : e.kind = .negative := by
        rcases tw.ok'.kind with hp | hp
        · have := (tw.ok'.past hp).1; omega
        · exact hp
      refine usedE hp ?_
      unfold Stage.used
      rwa [hA, ← last_child tw.ok', last_state tw.ok']

end CriticalFK.P1927
