import CriticalFK.P1927Helper

/-! P1927, kind `.negative`: the retained part of the two helpers as a `Duo`, and every edge of the second disk in use. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}
  {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} {R : PassageRecord} (hb : Big e r P) {tw : Twins W W' e r P R}

/-- The disk in use of a loss has the colour of the whole disk. -/
theorem used_blue {n : ℕ+} {M : ST1.Decorated n} {W : Stage M} (hk : W.Ok e r P) (hp : e.kind = .negative) : W.used.blue = W.disk.blue := by
  have w := mainW hk
  rcases Nat.lt_or_eq_of_le (step_le hk) with h | h
  · have b := w.blues W.step h.le
    rw [main0 hk] at b
    rw [← b]
    have st := w.step _ h
    have nf := loss_bridge hk hp h
    change EmbeddedStep _ _ W.used _ at st
    generalize stp W.trace W.step = g at *
    rcases g with ⟨_ | _, q⟩ | ⟨side, runs⟩
    · obtain ⟨-, -, -, -, -, b1, -, -⟩ := st
      exact b1
    · obtain ⟨-, D, -, -, -, -, -, -, b2, -⟩ := st
      exact b2
    · exact (nf side runs rfl).elim
  · have b := w.blues _ le_rfl
    rw [main0 hk] at b
    rw [← b, ← last_state hk, last_child hk, ← h]; rfl

/-- The two helpers from the end of the omitted first part on. -/
abbrev InnerDuo (tw : Twins W W' e r P R) (S : ℕ → TutteSide M → TutteSide M' → Prop) : Prop :=
  Duo (innerW tw.ok) (innerW tw.ok') (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r)
    (-W.offset - recordBound e P) (-W'.offset - recordBound e P) (recordBound e P - W.offset - W.run.perimeter + 1) (recordBound e P - W'.offset - W'.run.perimeter + 1)
    (-W.offset - dsp e P - osc e P) (osc e P + dsp e P - W.offset - W.run.perimeter + 1) (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) S

variable {S : ℕ → TutteSide M → TutteSide M' → Prop} (H : MainDuo tw S) (hp : e.kind = .negative)
  (N : InnerNums W.run W'.run W.offset W'.offset (helperInner e r) (helperOuterCut e r) (recordBound e P) (osc e P) (dsp e P))
include hb H hp N

theorem inner_duo : ∃ S₂, InnerDuo tw S₂ := by
  have w := innerW tw.ok
  have w' := innerW tw.ok'
  have lg := tw.ok.long
  have lg' := tw.ok'.long
  have h2 := hb.helper2
  have o := abs_le.1 N.off
  have o' := abs_le.1 N.off'
  have pe := N.per
  have pe' := N.per'
  have bd := bound_ge hb tw.regular
  have b1 := hb.small
  have b2 := hb.near
  have b3 := hb.osc0
  have b4 := hb.dsp0
  have q0 := abs_le.1 (N.osc _ le_rfl 0)
  have q1 := abs_le.1 (N.osc _ le_rfl 1)
  have q0' := abs_le.1 (N.osc' _ le_rfl 0)
  have q1' := abs_le.1 (N.osc' _ le_rfl 1)
  have pp := tw.ok.polyPerimeter
  have pp' := tw.ok'.polyPerimeter
  have e0 : W.run.height 0 = 0 := by rw [ht_eq, path_zero]
  have f0 : W.run.floor 0 = -((W.run.perimeter : ℤ) - 1) := by rw [fl_eq, path_zero]; ring
  have lab : ∀ y, helperInner e r ≤ y → y ≤ helperOuterCut e r → W'.run.height y - (-W'.offset - recordBound e P) = W.run.height y - (-W.offset - recordBound e P) ∧
      W'.run.floor y - (recordBound e P - W'.offset - W'.run.perimeter + 1) = W.run.floor y - (recordBound e P - W.offset - W.run.perimeter + 1) ∧
      -W.offset - recordBound e P ≤ W.run.height y ∧ W.run.floor y ≤ recordBound e P - W.offset - W.run.perimeter + 1 := fun y h3 h4 => by
    have p0 := N.path0 y h3 h4
    have p1 := N.path1 y h3 h4
    simp only [ht_eq, fl_eq]; omega
  have lab₁ : ∀ i ≤ 0, _ := fun i hi => lab (helperInner e r + i) (by omega) (by omega)
  have lab₂ : ∀ i ≤ helperOuterCut e r - helperInner e r, _ := fun i hi => lab (helperInner e r + 0 + 0 + i) (by omega) (by omega)
  have ret : ∀ y y', Ret (helperInner e r) (helperInner e r) 0 0 (helperOuterCut e r - helperInner e r) y y' → Ret 0 0 0 (helperInner e r) (helperOuterCut e r - helperInner e r) y y' := by
    rintro y y' (⟨i, hi, -⟩ | ⟨i, hi, rfl, rfl⟩)
    · omega
    · exact .inr ⟨i, hi, by omega, by omega⟩
  obtain ⟨S₂, hS, hS2⟩ := pars_of w w' (a := helperInner e r) (a' := helperInner e r) (n₁ := 0) (c := 0) (n₂ := helperOuterCut e r - helperInner e r)
    (l := -W.offset - recordBound e P) (l' := -W'.offset - recordBound e P) (r := recordBound e P - W.offset - W.run.perimeter + 1) (r' := recordBound e P - W'.offset - W'.run.perimeter + 1)
    (by omega) (by omega) (by omega) (by omega) lab₁ lab₂ (fun y y' h => inner_eq tw y y' (ret y y' h))
    (by rw [inner0 tw.ok, inner0 tw.ok', tw.ok.polyBlue, tw.ok'.polyBlue]
        exact (used_blue tw.ok hp).trans (tw.blue.trans (used_blue tw.ok' hp).symm))
  have nearS : ∀ i < (W.inner.state (helperInner e r)).filling.1, (-W.offset - dsp e P - osc e P ≤ W.run.height (helperInner e r) - i ∨
      W.run.height (helperInner e r) - i < osc e P + dsp e P - W.offset - W.run.perimeter + 1) → (W.inner.state (helperInner e r)).slotTrace i ⊆ W.near e r P := fun i hi h => by
    have p := w.per _ (show helperInner e r ≤ _ by omega)
    refine near_band_inner hb (.inr rfl) hi ?_
    rw [e0, f0, abs_le, abs_le]
    rw [ht_eq] at h p ⊢; rw [fl_eq] at p; omega
  refine ⟨S₂, ⟨by omega, by omega, by omega, by omega, lab₁, lab₂, by omega, fun x h1 h2 => ?_, fun x h1 h2 => ?_, H.disj, nearS, nearS, hS,
    fun x x' hx t t' h => ⟨inner_rel tw (ret x x' hx) ((hS2 x x' hx t t').1 h), inner_rel tw (ret x x' hx) ((hS2 x x' hx _ _).1 ((hS x x' hx).seam h)), (hS x x' hx).sim h⟩, fun x h1 h2 t h => by omega, ?_, ?_⟩⟩
  · obtain rfl : x = helperInner e r := by omega
    rw [ht_eq, fl_eq]; omega
  · obtain rfl : x = helperInner e r := by omega
    rw [ht_eq, fl_eq]; omega
  · rintro L s s' ⟨k, k', hk, hk', e1, e2, rfl, e3⟩
    by_cases hn : -W.offset - dsp e P - osc e P ≤ W.run.height (helperInner e r) - k ∨ W.run.height (helperInner e r) - k < osc e P + dsp e P - W.offset - W.run.perimeter + 1
    · refine .inr (.inl ⟨by rw [← sd_trace e1]; exact nearS k hk hn, ?_⟩)
      rcases inner_gap_cls hb H hp N le_rfl hk' e2 with h3 | h3
      · exact h3
      · omega
    · obtain ⟨i, h3, h4, h5⟩ := inner_old hb N tw.ok e1 (by omega)
      obtain ⟨i', h3', h4', h5'⟩ := inner_old' hb N tw.ok' le_rfl e2 (by omega)
      rcases e3 with e3 | e3
      · exact poly_V hb H hp N (k := i - W.offset) (by rw [abs_le]; omega) h3 h3' (.inl (by omega)) (.inl (by omega)) h4 h4'
      · exact poly_V hb H hp N (k := i - W.offset - W.poly.filling.1) (by rw [abs_le]; omega) h3 h3' (.inr (by omega)) (.inr (by omega)) h4 h4'
  · intro j hj s' hs h1 h2
    obtain ⟨i', h3', h4', h5'⟩ := inner_old' hb N tw.ok' le_rfl hs (by omega)
    exact poly_cls hb H hp N h3' h4' fun κ hκ => by have := abs_le.1 hκ; omega

omit H hp N in
/-- After the retained part everything is far. -/
theorem inner_tail_cls {S₂ : ℕ → TutteSide M → TutteSide M' → Prop} (I : InnerDuo tw S₂) {y j : ℕ} {s'} (h1 : helperOuterCut e r ≤ y) (h2 : y ≤ W'.run.steps.length)
    (hj : j < (W'.inner.state y).filling.1) (hs : sd (W'.inner.state y) j = some s') : Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) s' := by
  have w' := innerW tw.ok'
  have h3 := hb.helper2
  rcases w'.prov h1 h2 hj hs with ⟨x, h4, h5, t, h6, h7⟩ | ⟨i, h4, h5, -⟩
  · exact .inl ⟨t, h6, outs_inner tw.ok' hb h4 (by omega) h7.1⟩
  · have st := I.state₂ le_rfl
    have v := I.v₂ _ le_rfl
    have md := I.mid₂ _ le_rfl
    rw [show helperInner e r + 0 + 0 + (helperOuterCut e r - helperInner e r) = helperOuterCut e r by omega] at st v md
    rcases Two.partner st h4 h5 with ⟨s, L, h6, -⟩ | h6
    · refine (v L s s' h6).toFar I.disj ?_
      obtain ⟨k, k', -, -, e3, -⟩ := h6
      obtain ⟨a, rfl⟩ := sd_mem e3
      exact (trace_cell _ a).trans (inner_far tw.ok le_rfl tw.ok.long)
    · exact md i h4 s' h5 h6.1 h6.2

/-- Every edge of the second starting polygon. -/
theorem inner_edge {S₂ : ℕ → TutteSide M → TutteSide M' → Prop} (I : InnerDuo tw S₂) {q'} (hq : .inr q' ∈ range W'.poly.dart) :
    Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) (.inr q') := by
  have w' := innerW tw.ok'
  have h3 := hb.helper2
  have lg := tw.ok'.long
  have fl : ∀ x ≤ W'.run.steps.length, ∀ {s}, s ∈ range (W'.inner.state x).dart → tutteFlip M' s ∈ range (W'.inner.state x).dart := fun x hx _ h => mem_flip (w'.geo x hx) h
  obtain ⟨p', hp'⟩ : ∃ p', tutteFlip M' (.inr q') = .inr p' := ⟨_, rfl⟩
  rw [← inner0 tw.ok'] at hq
  have last : ∀ {y}, helperOuterCut e r ≤ y → y ≤ W'.run.steps.length → ∀ {q}, .inr q ∈ range (W'.inner.state y).dart → Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
    intro y h1 h2 q hq
    rcases behind_last (w'.geo y h2) hq with ⟨t, h4, h5⟩ | ⟨i, h4, h5⟩
    · exact .inl ⟨t, h4, outs_inner tw.ok' hb h1 h2 h5⟩
    · exact inner_tail_cls hb I h1 h2 h4 h5
  rcases Walk.ownerB (S := W'.inner.state) (Nat.zero_le _) (le_refl W'.run.steps.length) hq with ⟨y, -, hy, h1, h2⟩ | h1
  · have h1' := fl y hy.le h1
    have h2' : tutteFlip M' (.inr q') ∉ range (W'.inner.state (y+1)).dart := fun h => h2 (by have := fl (y+1) hy h; rwa [P70.tutteFlip_involutive] at this)
    rcases lt_or_ge y (helperInner e r) with h4 | h4
    · rw [hp'] at h1' h2'
      exact .inr (.inl ⟨inner_gap_side hb H hp N h4 h1 h2, hp' ▸ inner_gap_side hb H hp N h4 h1' h2'⟩)
    rcases lt_or_ge y (helperOuterCut e r) with h5 | h5
    · exact I.edge h4 (by omega) h1 h2
    · rw [hp'] at h1'
      exact .inr (.inr ⟨last h5 hy.le h1, hp' ▸ last h5 hy.le h1'⟩)
  · have h1' := fl _ le_rfl h1
    rw [hp'] at h1'
    exact .inr (.inr ⟨last lg le_rfl h1, hp' ▸ last lg le_rfl h1'⟩)

/-- Every edge of the second disk in use. -/
theorem used_edge {S₂ : ℕ → TutteSide M → TutteSide M' → Prop} (I : InnerDuo tw S₂) {q'} (hq : .inr q' ∈ range W'.used.dart) :
    Two.EdgeOK (W.near e r P) (W.far e r P) (RelS W W' e r P) (W'.Gap e r P) (OutS W W' e r P) (.inr q') := by
  by_cases h : .inr q' ∈ range W'.poly.dart
  · exact inner_edge hb H hp N I h
  have g := used_geo tw.ok'
  have gP := tw.ok'.polyGeo
  obtain ⟨p', hp'⟩ : ∃ p', tutteFlip M' (.inr q') = .inr p' := ⟨_, rfl⟩
  have o' := abs_le.1 N.off'
  have pe' := N.per'
  rw [tw.ok'.polyPerimeter] at pe'
  have bd := bound_ge hb tw.regular
  have b1 := hb.small
  have b2 := hb.near
  have b3 := hb.osc0
  have side : ∀ {q}, .inr q ∈ range W'.used.dart → .inr q ∉ range W'.poly.dart → Cls (W.far e r P) (RelS W W' e r P) (OutS W W' e r P) (.inr q) := by
    intro q h1 h2
    rcases behind_last g h1 with ⟨t, h3, h4⟩ | ⟨m, h3, h4⟩
    · exact .inl ⟨t, h3, outs_poly tw.ok' hb h4 fun h5 => h2 (h3 ▸ (has_seam gP h5).2)⟩
    · refine used_cls hb H hp h3 h4 ?_
      by_contra h5
      have h5 := not_lt.1 h5
      have h6 := abs_le.1 h5
      obtain ⟨-, h7⟩ := arc_int tw.ok' hb hp h5 (m := m) (by omega)
      rw [h4] at h7
      exact h2 (sd_mem h7)
  have h1' := mem_flip g hq
  have h2' : tutteFlip M' (.inr q') ∉ range W'.poly.dart := fun h1 => h (by have := mem_flip gP h1; rwa [P70.tutteFlip_involutive] at this)
  rw [hp'] at h1' h2'
  exact .inr (.inr ⟨side hq h, hp' ▸ side h1' h2'⟩)

end CriticalFK.P1927
