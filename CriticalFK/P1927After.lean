import CriticalFK.P1927Main

/-! P1927: the `Duo` of the main explorations, and the slots after the second outer cut. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord}

theorem label_cases (W : Stage M) (W' : Stage M') (e : PassageCase) :
    W.label e = W.trace.height W.base ∧ W'.label e = W'.trace.height W'.base ∨ W.label e = W.trace.floor W.base ∧ W'.label e = W'.trace.floor W'.base := by
  unfold Stage.label SegmentTrace.label
  split_ifs
  exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl⟩]

/-- The two main walks with their relation. -/
abbrev MainDuo (tw : Twins W W' e r P R) (S : ℕ → TutteSide M → TutteSide M' → Prop) : Prop :=
  Duo (mainW tw.ok) (mainW tw.ok') (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r)
    (W.trace.height W.base - recordBound e P) (W'.trace.height W'.base - recordBound e P) (W.trace.floor W.base + recordBound e P) (W'.trace.floor W'.base + recordBound e P)
    (W.trace.height W.base - osc e P) (W.trace.floor W.base + osc e P) (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) S

theorem main_duo (hb : Big e r P) (tw : Twins W W' e r P R) (ap : Disjoint (W.near e r P) (W.far e r P)) :
    ∃ S, MainDuo tw S ∧ ∀ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' →
      ∀ t t', S x (.inl t) (.inl t') ↔ StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) t t' := by
  have N := twin_nums hb tw
  have w := mainW tw.ok
  have w' := mainW tw.ok'
  obtain ⟨c1, c2⟩ := N.cut
  obtain ⟨c1', c2'⟩ := N.cut'
  have io₁ := N.io₁
  have io₂ := N.io₂
  have bd := bound_ge hb tw.regular
  have bn := hb.near
  have bs' := hb.small
  have b0 := hb.osc0
  have b1 := hb.dsp0
  have sep := N.sep
  have sep' := N.sep'
  have eh : ∀ (T : SegmentTrace) (u : ℕ), T.height u = T.path u 0 := fun _ _ => rfl
  have ef : ∀ (T : SegmentTrace) (u : ℕ), T.floor u = -T.path u 1 - ((T.perimeter : ℤ) - 1) := fun _ _ => rfl
  have lab₁ : ∀ i ≤ outerCut e r false - innerCut e r, W'.trace.height (W'.base - outerCut e r false+i) - (W'.trace.height W'.base - recordBound e P) = W.trace.height (W.base - outerCut e r false+i) - (W.trace.height W.base - recordBound e P) ∧
      W'.trace.floor (W'.base - outerCut e r false+i) - (W'.trace.floor W'.base + recordBound e P) = W.trace.floor (W.base - outerCut e r false+i) - (W.trace.floor W.base + recordBound e P) ∧
      W.trace.height W.base - recordBound e P ≤ W.trace.height (W.base - outerCut e r false+i) ∧ W.trace.floor (W.base - outerCut e r false+i) ≤ W.trace.floor W.base + recordBound e P := fun i hi => by
    have p0 := N.path₁ i hi 0; have p1 := N.path₁ i hi 1
    have q0 := abs_le.1 (N.lab₁ i hi 0); have q1 := abs_le.1 (N.lab₁ i hi 1)
    simp only [eh, ef]; omega
  have lab₂ : ∀ i ≤ outerCut e r true - innerCut e r, W'.trace.height (W'.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) - (W'.trace.height W'.base - recordBound e P) =
        W.trace.height (W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) - (W.trace.height W.base - recordBound e P) ∧
      W'.trace.floor (W'.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) - (W'.trace.floor W'.base + recordBound e P) =
        W.trace.floor (W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) - (W.trace.floor W.base + recordBound e P) ∧
      W.trace.height W.base - recordBound e P ≤ W.trace.height (W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) ∧
      W.trace.floor (W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i) ≤ W.trace.floor W.base + recordBound e P := fun i hi => by
    have p0 := N.path₂ i hi 0; have p1 := N.path₂ i hi 1
    have q0 := abs_le.1 (N.lab₂ i hi 0); have q1 := abs_le.1 (N.lab₂ i hi 1)
    rw [show W'.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i = W'.base + innerCut e r + i by omega,
      show W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+i = W.base + innerCut e r + i by omega]
    simp only [eh, ef]; omega
  have low : ∀ x, W.base - innerCut e r ≤ x → x ≤ W.base + innerCut e r → |W.trace.height x - W.trace.height W.base| ≤ osc e P ∧ |W.trace.floor x - W.trace.floor W.base| ≤ osc e P := fun x h1 h2 => by
    have p0 := N.osc x h1 h2 0; have p1 := N.osc x h1 h2 1
    rw [abs_le] at p0 p1 ⊢; rw [abs_le]
    simp only [eh, ef]; omega
  have low' : ∀ x, W'.base - innerCut e r ≤ x → x ≤ W'.base + innerCut e r → |W'.trace.height x - W'.trace.height W'.base| ≤ osc e P ∧ |W'.trace.floor x - W'.trace.floor W'.base| ≤ osc e P := fun x h1 h2 => by
    have p0 := N.osc' x h1 h2 0; have p1 := N.osc' x h1 h2 1
    rw [abs_le] at p0 p1 ⊢; rw [abs_le]
    simp only [eh, ef]; omega
  have nearS : ∀ x, x = W.base - innerCut e r ∨ x = W.base + innerCut e r → ∀ i < (W.main.state x).filling.1,
      (W.trace.height W.base - osc e P ≤ W.trace.height x - i ∨ W.trace.height x - i < W.trace.floor W.base + osc e P) → (W.main.state x).slotTrace i ⊆ W.near e r P := fun x hx i hi h => by
    have q := low x (by omega) (by omega)
    have p := w.per x (by omega)
    rw [abs_le, abs_le] at q
    refine near_band tw.ok hb hx hi ?_
    rw [abs_le, abs_le]; omega
  obtain ⟨S, hS, hS2⟩ := pars_of w w' (a := W.base - outerCut e r false) (a' := W'.base - outerCut e r false) (n₁ := outerCut e r false - innerCut e r) (c := 2*innerCut e r) (n₂ := outerCut e r true - innerCut e r)
    (by omega) (by omega) sep sep' lab₁ lab₂ (main_eq tw hb) (by rw [main0 tw.ok, main0 tw.ok']; exact tw.blue)
  have hA := step_out tw.ok
  have hA' := step_out tw.ok'
  refine ⟨S, ⟨by omega, by omega, sep, sep', lab₁, lab₂, by omega, fun x h1 h2 => ?_, fun x h1 h2 => ?_, ap, ?_, ?_, hS,
    fun x x' hx t t' h => ⟨main_rel tw hb hx ((hS2 x x' hx t t').1 h), main_rel tw hb hx ((hS2 x x' hx _ _).1 ((hS x x' hx).seam h)), (hS x x' hx).sim h⟩, fun x h1 h2 t h => own_gap tw.ok' hb (by omega) (by omega) h, ?_, ?_⟩, hS2⟩
  · have := low x (by omega) (by omega); rw [abs_le, abs_le] at this; omega
  · have := low' x (by omega) (by omega); rw [abs_le, abs_le] at this; omega
  · exact nearS _ (by omega)
  · exact nearS _ (by omega)
  · rintro L s s' ⟨k, k', hk, hk', e1, e2, rfl, e3⟩
    rcases tw.ok.kind with hp | hp
    · have lc := label_cases W W' e
      have p := (tw.ok.past hp).1
      have p' := (tw.ok'.past hp).1
      by_cases hw : W.label e - seamFar e P ≤ W.trace.height (W.base - outerCut e r false) - k ∧ W.trace.height (W.base - outerCut e r false) - k < W.label e + seamFar e P
      · exact ring_window hb tw hp hk hk' e1 e2 (by omega) hw.1 hw.2
      · exact .inr (.inr ⟨far_ring tw.ok hb hp (by omega) le_rfl hk e1 (by omega), .inl (out_after_ring tw.ok' hb hp (by omega) le_rfl hk' e2 (by omega))⟩)
    · have p := (tw.ok.future hp).1
      have p' := (tw.ok'.future hp).1
      exact .inr (.inr ⟨far_before tw.ok le_rfl (by omega) hk e1, .inl (out_before tw.ok' hb le_rfl (by omega) hk' e2)⟩)
  · intro j hj s' hs h1 h2
    rcases tw.ok.kind with hp | hp
    · have lc := label_cases W W' e
      have p' := (tw.ok'.past hp).1
      exact .inl (out_after_ring tw.ok' hb hp (by omega) le_rfl hj hs (by omega))
    · have p' := (tw.ok'.future hp).1
      exact .inl (out_before tw.ok' hb le_rfl (by omega) hj hs)

/-- A loss aperture is a bridge, or the survivor. -/
theorem loss_bridge (hk : W.Ok e r P) (hp : e.kind = .negative) (hA : W.step < W.trace.steps.length) : ∀ side runs, stp W.trace W.step ≠ .face side runs := by
  intro side runs h
  obtain ⟨p1, -, p2, -⟩ := hk.future hp
  have i0 := p2 W.step p1 le_rfl
  have hs := hk.slot
  obtain ⟨x, hx, hx'⟩ := stp_some hA
  unfold SegmentTrace.apertureSlot at hs
  rw [show W.trace.steps[W.step]?.map Prod.fst = some (.face side runs) by rw [hx, ← h, hx']; rfl] at hs
  unfold SegmentTrace.Inside at i0
  cases side <;> simp only at hs <;> split_ifs at hs with hc <;> omega

section After
variable (hb : Big e r P) {tw : Twins W W' e r P R} {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S)
include hb H

/-- The slots at the second outer cut whose partners are far. -/
theorem cut_far {i : ℕ} {s'} (hi : i < (W'.main.state (W'.base + outerCut e r true)).filling.1) (hs : sd (W'.main.state (W'.base + outerCut e r true)) i = some s')
    (hf : ∀ j < (W.main.state (W.base + outerCut e r true)).filling.1, ∀ s, sd (W.main.state (W.base + outerCut e r true)) j = some s →
      (W.trace.height (W.base + outerCut e r true) - j - W.label e = W'.trace.height (W'.base + outerCut e r true) - i - W'.label e ∨ W.trace.height (W.base + outerCut e r true) - j < W.label e - seamFar e P - 1 ∨ W.label e + seamFar e P ≤ W.trace.height (W.base + outerCut e r true) - j) →
      tutteSideTrace M s ⊆ W.far e r P) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have c := tw.ok.cuts
  have c' := tw.ok'.cuts
  have io₁ := hb.io₁
  have io₂ := hb.io₂
  have sep := H.sep
  have sep' := H.sep'
  have lc := label_cases W W' e
  have bd := bound_ge hb tw.regular
  have bn := hb.near
  have e1 : W.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+(outerCut e r true - innerCut e r) = W.base + outerCut e r true := by omega
  have e1' : W'.base - outerCut e r false+(outerCut e r false - innerCut e r)+2*innerCut e r+(outerCut e r true - innerCut e r) = W'.base + outerCut e r true := by omega
  have st := H.state₂ le_rfl
  have v := H.v₂ _ le_rfl
  have md := H.mid₂ _ le_rfl
  rw [e1, e1'] at st v
  rw [e1'] at md
  rcases Two.partner st hi hs with ⟨s, L, h6, h7⟩ | h6
  · refine (v L s s' h6).toFar H.disj ?_
    obtain ⟨k, k', hk, -, e3, -, rfl, -⟩ := h6
    exact hf k hk s e3 (by omega)
  · exact md i hi s' hs h6.1 h6.2

/-- After the second outer cut of a sample with a ring everything is far. -/
theorem after_ring (hp : e.kind = .positive) {x j : ℕ} {s'} (h1 : W'.base + outerCut e r true ≤ x) (h2 : x ≤ W'.trace.steps.length) (hj : j < (W'.main.state x).filling.1)
    (hs : sd (W'.main.state x) j = some s') : Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have p := (tw.ok.past hp).1
  have p' := (tw.ok'.past hp).1
  have c := tw.ok.cuts
  rcases (mainW tw.ok').prov h1 h2 hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, -⟩
  · exact .inl ⟨t, h5, outs_main tw.ok' hb (by omega) (by omega) (.inr h3) h6⟩
  · refine cut_far hb H h3 h4 fun j hj s hs _ => ?_
    obtain ⟨a, rfl⟩ := sd_mem hs
    exact (trace_cell _ a).trans (state_far tw.ok (by omega) le_rfl c.2.le (by omega))

/-- Before the loss: outside of the window everything is far. -/
theorem before_loss (hp : e.kind = .negative) {x j : ℕ} {s'} (h1 : W'.base + outerCut e r true ≤ x) (h2 : x ≤ W'.step) (hj : j < (W'.main.state x).filling.1)
    (hs : sd (W'.main.state x) j = some s') (hL : W'.trace.height x - j < W'.label e - seamFar e P - 1 ∨ W'.label e + seamFar e P ≤ W'.trace.height x - j) :
    Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  obtain ⟨p, -⟩ := tw.ok.future hp
  obtain ⟨p', q', -⟩ := tw.ok'.future hp
  have cl := tw.ok'.clear x (fun h => by rw [hp] at h; cases h) (fun _ => ⟨h1, h2⟩)
  have b1 := to_int cl.1
  have b2 := to_int cl.2
  have bg := hb.far
  have bn := hb.near
  rcases (mainW tw.ok').prov h1 (by omega) hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, h5⟩
  · exact .inl ⟨t, h5, outs_main tw.ok' hb (by omega) (by omega) (.inr h3) h6⟩
  · have key : W'.trace.height (W'.base + outerCut e r true) - i < W'.label e - seamFar e P - 1 ∨ W'.label e + seamFar e P ≤ W'.trace.height (W'.base + outerCut e r true) - i := by
      rcases h5 with ⟨rfl, rfl⟩ | ⟨-, h5, h6, h7⟩
      · exact hL
      · rcases Nat.eq_zero_or_pos j with rfl | h8
        · have := h7 rfl; omega
        · have := h6 h8; omega
    exact cut_far hb H h3 h4 fun k hk s hs h => far_loss tw.ok hb hp le_rfl p hk hs (by omega)

/-- After the loss everything is far. -/
theorem after_loss (hp : e.kind = .negative) {x j : ℕ} {s'} (h1 : W'.step < x) (h2 : x ≤ W'.trace.steps.length) (hj : j < (W'.main.state x).filling.1)
    (hs : sd (W'.main.state x) j = some s') : Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  obtain ⟨p', q', i0, i1⟩ := tw.ok'.future hp
  have w := mainW tw.ok'
  have hA : W'.step < W'.trace.steps.length := by omega
  rcases w.prov (show W'.step + 1 ≤ x from h1) h2 hj hs with ⟨y, h3, h4, t, h5, h6⟩ | ⟨i, h3, h4, -⟩
  · exact .inl ⟨t, h5, outs_main tw.ok' hb (by omega) (by omega) (.inr (by omega)) h6⟩
  · have g := w.geo _ hA.le
    have st := w.step _ hA
    have en := tw.ok'.ends (W'.step+1) (.inr rfl) hA
    have b3 := to_int_abs en.1
    have b4 := to_int_abs en.2
    have i1 := i1 hA
    have q1 := w.per (W'.step+1) hA
    have q0 := w.hs W'.step hA
    have bg := hb.far
    have bn := hb.near
    unfold SegmentTrace.Inside at i1
    have lab : ∀ k : ℕ, k < (W'.main.state (W'.step+1)).filling.1 → W'.trace.height (W'.step+1) - k < W'.label e - seamFar e P - 1 ∨ W'.label e + seamFar e P + 1 ≤ W'.trace.height (W'.step+1) - k ∧
        W'.label e + seamFar e P + 1 < W'.trace.floor (W'.step+1) := by
      intro k hk
      by_cases h : W'.trace.floor (W'.step+1) < W'.label e
      · have h' : W'.trace.height (W'.step+1) ≤ W'.label e := by by_contra h2; exact i1 ⟨h, by omega⟩
        rw [abs_of_nonneg (by omega)] at b3; omega
      · rw [abs_of_nonpos (by omega)] at b4; omega
    have l1 := lab i h3
    rcases slot_from g st h3 h4 with ⟨⟨t, h5, h6⟩, -⟩ | ⟨i', h5, h6, h7, h8⟩
    · exfalso
      rcases own_cases g st h6 with h7 | ⟨side, runs, _, _, h7, -⟩
      · have h8 := (has_seam (used_geo tw.ok') h7).2
        exact disjoint_left.1 (child_sub g st).2 h8 (h5 ▸ sd_mem h4)
      · exact loss_bridge tw.ok' hp hA side runs h7
    · refine before_loss hb H hp p' le_rfl h6 h7 ?_
      rcases h8 with h8 | ⟨rfl, h8, h9⟩
      · omega
      · have : lft (stp W'.trace W'.step) = 0 := by simp [lft, h9]
        have l2 := w.fs W'.step hA
        omega
end After

end CriticalFK.P1927
