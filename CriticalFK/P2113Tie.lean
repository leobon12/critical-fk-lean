import CriticalFK.P2113Duo

/-! P2113: the minima of a side before and after one cut compare in the same way in x and in y (`Duo.abut`). Where they are of different order this is `FarOrder`; where they are equal it follows from `P2113Cuts` and from the side of the designated jump. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1513

/-! Names of times. -/

theorem same_time {i : ℕ} {t t'} (H : SameTime t t') : (t = .beforeJump i → t' = .beforeJump i) ∧ (t = .afterJump i → t' = .afterJump i) := by
  cases t <;> cases t' <;> simp_all [SameTime]

theorem twin_time {h h' n n' t t'} (F : SameForm (mosaicRequests h) (mosaicRequests h')) (T : TwinCut h h' n n' t t') : SameTime t t' := by
  cases T with
  | start => trivial
  | @first i r r' a b c d e f => 
    have := (F.form _ _ _ a b).1
    cases r <;> cases r' <;> first | exact this.elim | exact this.1 | exact this | exact rfl | exact absurd e (by simp [P866.moves])
  | @last i r r' a b c d e f =>
    have := (F.form _ _ _ a b).1
    cases r <;> cases r' <;> first | exact this.elim | exact this.2 | exact this | exact rfl | exact absurd e (by simp [P866.moves])

/-! One stage. -/

theorem low_union {x : PalmSample} {n l k r} (h1 : l ≤ k) (h2 : k ≤ r) (s : F14.Side) : low x n l r s = min (low x n l k s) (low x n k r s) := by
  induction r, h2 using Nat.le_induction with
  | base =>
    rw [low_self]
    rcases h1.eq_or_lt with rfl | h
    · rw [low_self, min_self]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show l + m + 1 = (l + m) + 1 from rfl, low_succ (by omega)]; omega
  | succ r h ih => rw [low_succ (h1.trans h), low_succ h, ih, min_assoc]

/-- A step changes its own side only. -/
theorem step_other {x : PalmSample} {n : S12.Address} {l : ℕ} {z e s} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) (hs : e.step.side ≠ s) : sideLen x n (l + 1) s = sideLen x n l s := by
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x n = some c := by
    obtain ⟨c, hc, -⟩ := Option.bind_eq_some_iff.mp hz
    exact ⟨c, hc⟩
  obtain ⟨z', hz', hv, -, -, h1⟩ := P872.step_data hc he
  cases hz.symm.trans hz'
  obtain ⟨-, -, -, hl, -⟩ := hv
  have e1 : sideLen x n (l + 1) s = e.after.frame.lengths.get s := by simp only [sideLen, h1]; cases s <;> rfl
  have e2 : sideLen x n l s = z.frame.lengths.get s := by simp only [sideLen, hz]; cases s <;> rfl
  rw [e1, e2]
  cases hq : e.step with
  | bridge s' k =>
    rw [hq] at hl hs
    simp only [lengthStep] at hl
    split_ifs at hl with h3
    rw [← Option.some.inj hl]
    have hs : s' ≠ s := hs
    cases s <;> cases s' <;> first | exact absurd rfl hs | rfl
  | face s' runs =>
    rw [hq] at hl hs
    simp only [lengthStep] at hl
    split_ifs at hl with h3
    rw [← Option.some.inj hl]
    have hs : s' ≠ s := hs
    cases s <;> cases s' <;> first | exact absurd rfl hs | rfl

section run
variable {A : Run} {n : S12.Address} {s : F14.Side} {j : ℕ}

theorem low_cut {t c u} (h1 : Stp (A.stage j) n t ≤ Stp (A.stage j) n c) (h2 : Stp (A.stage j) n c ≤ Stp (A.stage j) n u) : A.low n t u s j = min (A.low n t c s j) (A.low n c u s j) := by
  have := low_union (x := A.X j) (n := n) h1 h2 s
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = min ((P965.low _ _ _ _ _ : ℕ) : ℤ) ((P965.low _ _ _ _ _ : ℕ) : ℤ)
  exact_mod_cast this

theorem low_flat {t c u} (h : Stp (A.stage j) n t = Stp (A.stage j) n c) : A.low n t u s j = A.low n c u s j := by
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = ((P965.low _ _ _ _ _ : ℕ) : ℤ)
  rw [show requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n t = requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n c from h]

theorem low_flat' {t c u} (h : Stp (A.stage j) n u = Stp (A.stage j) n c) : A.low n t u s j = A.low n t c s j := by
  change ((P965.low _ _ _ _ _ : ℕ) : ℤ) = ((P965.low _ _ _ _ _ : ℕ) : ℤ)
  rw [show requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n u = requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n c from h]

theorem low_pair {t u} (h : Stp (A.stage j) n u = Stp (A.stage j) n t + 1) : A.low n t u s j = min (A.low n t t s j) (A.low n u u s j) := by
  have := low_succ (x := A.X j) (n := n) (le_refl (Stp (A.stage j) n t)) s
  rw [point_low (t := u), h]
  change ((P965.low _ _ _ (requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n u) _ : ℕ) : ℤ) = _
  rw [show requestStep (A.X j) (A.P j) (mosaicRequests A.h) A.m n u = Stp (A.stage j) n t + 1 from h]
  change ((P965.low (A.X j) n (Stp (A.stage j) n t) _ _ : ℕ) : ℤ) = min ((P965.low (A.X j) n (Stp (A.stage j) n t) (Stp (A.stage j) n t) _ : ℕ) : ℤ) _
  exact_mod_cast this

/-- The other side of a designated jump. -/
theorem jump_other (hA : Adms (A.stage j)) {i r} (hi : (mosaicRequests A.h)[i]? = some r) (hj : r.isJump = true) {e} (he : evt (A.stage j) i = some e) (hs : e.step.side ≠ s) :
    A.low r.address (.beforeJump i) (.beforeJump i) s j = A.low r.address (.afterJump i) (.afterJump i) s j ∧ Stp (A.stage j) r.address (.afterJump i) = Stp (A.stage j) r.address (.beforeJump i) + 1 := by
  have h2 : Stp (A.stage j) r.address (.afterJump i) = Stp (A.stage j) r.address (.beforeJump i) + 1 := after_eq (h := A.h) (des (S := A.stage j) hA hi hj)
  obtain ⟨w, e', k3, k4, -⟩ := jump_data (S := A.stage j) hA hi hj
  cases he.symm.trans k4
  refine ⟨?_, h2⟩
  rw [point_low, point_low, h2]
  exact_mod_cast (step_other k3.1 k3.2 hs).symm
end run

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
section duo
variable (D : Duo p z h p' z' h')
include D

/-- A side which does not move at a jump, while the other one does, does not move in the other run. -/
theorem Duo.still {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hj : r.isJump = true) (hj' : r'.isJump = true) {s : F14.Side}
    (H : ¬ ∀ s, ∀ᶠ j in atTop, (run p z h).low r.address (.beforeJump i) (.beforeJump i) s j = (run p z h).low r.address (.afterJump i) (.afterJump i) s j)
    (hs : ∀ᶠ j in atTop, (run p z h).low r.address (.beforeJump i) (.beforeJump i) s j = (run p z h).low r.address (.afterJump i) (.afterJump i) s j) :
    ∀ᶠ j in atTop, (run p' z' h').low r'.address (.beforeJump i) (.beforeJump i) s j = (run p' z' h').low r'.address (.afterJump i) (.afterJump i) s j := by
  obtain ⟨s₀, h0⟩ := D.one.sides h1 hj
  by_cases e : s₀ = s
  · subst e
    refine absurd (fun s => ?_) H
    by_cases e : s₀ = s
    · exact e ▸ hs
    · filter_upwards [h0, D.adms.1] with j q1 q2
      obtain ⟨w, e', k3, k4, -⟩ := jump_data (S := (run p z h).stage j) q2 h1 hj
      exact (jump_other (A := run p z h) q2 h1 hj k4 (by rw [q1 _ k4]; exact e)).1
  · filter_upwards [h0, D.adms.1, D.adms.2, D.walk] with j q1 q2 q3 q4
    obtain ⟨w, e₁, -, k4, -⟩ := jump_data (S := (run p z h).stage j) q2 h1 hj
    obtain ⟨w', e₂, -, k5, -⟩ := jump_data (S := (run p' z' h').stage j) q3 h2 hj'
    have q4 : (evt ((run p z h).stage j) i).map (·.step.side) = (evt ((run p' z' h').stage j) i).map (·.step.side) := q4.side i r h1 hj
    rw [k4, k5] at q4
    have q4 : e₁.step.side = e₂.step.side := Option.some.inj q4
    exact (jump_other (A := run p' z' h') q3 h2 hj' k5 (by rw [← q4, q1 _ k4]; exact e)).1

/-- Minima over two windows with a common cut c: if they are far apart in x, they have the same strict order in y. -/
theorem Duo.far_low {n n' t t' u u' v v' w w' c c'} (s) (ho : Opened h h' n n') (a : TwinCut h h' n n' t t') (b : TwinCut h h' n n' u u') (a₁ : TwinCut h h' n n' v v') (b₁ : TwinCut h h' n n' w w')
    (k : TwinCut h h' n n' c c') (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n c) (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n u)
    (h3 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n v ≤ Stp ((run p z h).stage j) n c) (h4 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n w)
    (H : Far p ((run p z h).low n t u s) ((run p z h).low n v w s)) : ∀ᶠ j in atTop, (run p' z' h').low n' t' u' s j < (run p' z' h').low n' v' w' s j := by
  obtain ⟨τ, a1, a2⟩ := tick_of a
  obtain ⟨υ, b1, b2⟩ := tick_of b
  obtain ⟨τ₁, c1, c2⟩ := tick_of a₁
  obtain ⟨υ₁, d1, d2⟩ := tick_of b₁
  obtain ⟨σ, k1, k2⟩ := tick_of k
  obtain ⟨i, r, r', o1, o2, o3, o4, o5, o6⟩ := ho
  have hl : r'.address.length = r.address.length := (D.form.form _ _ _ o1 o2).2.2
  have ad : ∀ j, ((run p z h).stage j).addr i r.address.length = n ∧ ((run p' z' h').stage j).addr i r.address.length = n' := fun j => by
    unfold Stage.addr
    rw [show ((run p z h).stage j).req i = some r from o1, show ((run p' z' h').stage j).req i = some r' from o2]
    simp only [Option.map_some, Option.getD_some]
    rw [List.take_length, ← hl, List.take_length]; exact ⟨o3, o4⟩
  have g1 := (D.order a k).and h1 |>.mono fun j h => h.1.1 h.2
  have g2 := (D.order k b).and h2 |>.mono fun j h => h.1.1 h.2
  have g3 := (D.order a₁ k).and h3 |>.mono fun j h => h.1.1 h.2
  have g4 := (D.order k b₁).and h4 |>.mono fun j h => h.1.1 h.2
  -- the readings
  have R : ∀ᶠ j in atTop, Reads ((run p z h).stage j) (.low s τ υ σ) (((run p z h).stage j).addr i r.address.length) (.side s σ) ((run p z h).low n t u s j) ∧
      Reads ((run p z h).stage j) (.low s τ₁ υ₁ σ) (((run p z h).stage j).addr i r.address.length) (.side s σ) ((run p z h).low n v w s j) := by
    filter_upwards [D.adms.1, h1, h2, h3, h4] with j hA q1 q2 q3 q4
    rw [(ad j).1]
    rw [← (a1 _ rfl hA).2, ← (k1 _ rfl hA).2] at q1
    rw [← (b1 _ rfl hA).2, ← (k1 _ rfl hA).2] at q2
    rw [← (c1 _ rfl hA).2, ← (k1 _ rfl hA).2] at q3
    rw [← (d1 _ rfl hA).2, ← (k1 _ rfl hA).2] at q4
    have E : ((run p z h).stage j).Explored n := ⟨i, r, o1, o3, o5⟩
    have x1 := Reads.low (s := s) E (a1 _ rfl hA).1 (b1 _ rfl hA).1 (k1 _ rfl hA).1 q1 q2
    have x2 := Reads.low (s := s) E (c1 _ rfl hA).1 (d1 _ rfl hA).1 (k1 _ rfl hA).1 q3 q4
    rw [(a1 _ rfl hA).2, (b1 _ rfl hA).2] at x1
    rw [(c1 _ rfl hA).2, (d1 _ rfl hA).2] at x2
    exact ⟨x1, x2⟩
  have R' : ∀ᶠ j in atTop, Reads ((run p' z' h').stage j) (.low s τ υ σ) (((run p' z' h').stage j).addr i r.address.length) (.side s σ) ((run p' z' h').low n' t' u' s j) ∧
      Reads ((run p' z' h').stage j) (.low s τ₁ υ₁ σ) (((run p' z' h').stage j).addr i r.address.length) (.side s σ) ((run p' z' h').low n' v' w' s j) := by
    filter_upwards [D.adms.2, g1, g2, g3, g4] with j hA q1 q2 q3 q4
    rw [(ad j).2]
    rw [← (a2 _ rfl hA).2, ← (k2 _ rfl hA).2] at q1
    rw [← (b2 _ rfl hA).2, ← (k2 _ rfl hA).2] at q2
    rw [← (c2 _ rfl hA).2, ← (k2 _ rfl hA).2] at q3
    rw [← (d2 _ rfl hA).2, ← (k2 _ rfl hA).2] at q4
    have E : ((run p' z' h').stage j).Explored n' := ⟨i, r', o2, o4, o6⟩
    have x1 := Reads.low (s := s) E (a2 _ rfl hA).1 (b2 _ rfl hA).1 (k2 _ rfl hA).1 q1 q2
    have x2 := Reads.low (s := s) E (c2 _ rfl hA).1 (d2 _ rfl hA).1 (k2 _ rfl hA).1 q3 q4
    rw [(a2 _ rfl hA).2, (b2 _ rfl hA).2] at x1
    rw [(c2 _ rfl hA).2, (d2 _ rfl hA).2] at x2
    exact ⟨x1, x2⟩
  have uniq : ∀ {S : Stage} {t u v a l y y'}, Reads S (.low s t u v) a l y → Reads S (.low s t u v) a l y' → y = y' := by
    intro S t u v a l y y' a b; cases a; cases b; rfl
  obtain ⟨δ, hδ, h0⟩ := H
  filter_upwards [R, R', D.far i r.address.length (.low s τ υ σ) (.low s τ₁ υ₁ σ) (.side s σ) (by simp) (by simp) δ hδ (by filter_upwards [h0, R] with j q1 q2 v v' w w' q3; rwa [uniq q3.1 q2.1, uniq q3.2.1 q2.2])] with j r2 r3 r4
  exact r4 _ _ _ _ ⟨r2.1, r2.2, r3.1, r3.2⟩

/-- **Before and after one cut.** -/
theorem Duo.abut {n n' t t' u u' c c'} (s) (hn : Name h h' n n') (ho : Opened h h' n n') (a : TwinCut h h' n n' t t') (k : TwinCut h h' n n' c c') (b : TwinCut h h' n n' u u')
    (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n c) (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n u)
    (he : ∀ᶠ j in atTop, (run p z h).low n t c s j = (run p z h).low n c u s j) : ∀ᶠ j in atTop, (run p' z' h').low n' t' c' s j = (run p' z' h').low n' c' u' s j := by
  have N1 := (D.caller hn).1
  have rf : ∀ c, ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n c := fun c => .of_forall fun _ => le_rfl
  -- the partner of a jump
  have jmp : ∀ {i r}, (mosaicRequests h)[i]? = some r → r.address = n → r.isJump = true → ∀ {t t'}, TwinCut h h' n n' t t' → (t = .beforeJump i ∨ t = .afterJump i) →
      ∃ r', (mosaicRequests h')[i]? = some r' ∧ r'.address = n' ∧ r'.isJump = true ∧ (t = .beforeJump i → t' = .beforeJump i) ∧ (t = .afterJump i → t' = .afterJump i) ∧
        TwinCut h h' n n' (.beforeJump i) (.beforeJump i) ∧ TwinCut h h' n n' (.afterJump i) (.afterJump i) := by
    intro i r r1 r2 r3 t t' T ht
    obtain ⟨r', q1, q2, q3⟩ := D.partner r1
    have hj' : r'.isJump = true := (P2111.same_jump' q2).trans r3
    have ad : r'.address = n' := by
      obtain ⟨i₀, r₀, r₀', o1, o2, o3, o4, -, -⟩ := ho
      have := (D.form.names i i₀ r r₀ r' r₀' r1 o1 q1 o2 r.address.length le_rfl r₀.address.length le_rfl).2 (by rw [List.take_length, List.take_length, r2, o3])
      rw [← q3, List.take_length, ← (D.form.form _ _ _ o1 o2).2.2, List.take_length] at this
      exact this.trans o4
    have mv : ∀ {r : MosaicRequest}, r.isJump = true → P866.moves r = true := fun {r} h => by cases r <;> first | rfl | cases h
    have be : ∀ {r : MosaicRequest}, r.isJump = true → P1983.beg i r = .beforeJump i ∧ P1983.en i r = .afterJump i := fun {r} h => by cases r <;> first | exact ⟨rfl, rfl⟩ | cases h
    have tb := TwinCut.first r1 q1 r2 ad (mv r3) (mv hj')
    have ta := TwinCut.last r1 q1 r2 ad (mv r3) (mv hj')
    rw [(be r3).1, (be hj').1] at tb
    rw [(be r3).2, (be hj').2] at ta
    refine ⟨r', q1, ad, hj', fun e => ?_, fun e => ?_, tb, ta⟩ <;> subst e
    · exact same_time (twin_time D.form T) |>.1 rfl
    · exact same_time (twin_time D.form T) |>.2 rfl
  rcases order_or D.one N1 k.cut a.cut with e1 | e1
  · -- t = c
    have e1 := (h1.and e1).mono fun j h => le_antisymm h.1 h.2
    have e1' : ∀ᶠ j in atTop, Stp ((run p' z' h').stage j) n' t' = Stp ((run p' z' h').stage j) n' c' := by
      filter_upwards [e1, D.order a k, D.order k a] with j q1 q2 q3
      exact le_antisymm (q2.1 q1.le) (q3.1 q1.ge)
    suffices ∀ᶠ j in atTop, (run p' z' h').low n' c' c' s j = (run p' z' h').low n' c' u' s j by
      filter_upwards [this, e1'] with j q1 q2
      rw [low_flat q2, q1]
    have he : ∀ᶠ j in atTop, (run p z h).low n c u s j = (run p z h).low n c c s j := by
      filter_upwards [he, e1] with j q1 q2
      rw [← q1, low_flat q2]
    rcases order_or D.one N1 b.cut k.cut with e2 | e2
    · filter_upwards [h2, e2, D.order k b, D.order b k] with j q1 q2 q3 q4
      exact (low_flat' (le_antisymm (q4.1 q2) (q3.1 q1))).symm
    obtain ⟨i, r, r1, r2, r3, rfl, mv⟩ := tie_before D.one N1 k.cut b.cut s e2 he
    obtain ⟨r', q1, q2, q3, q4, -, tb, ta⟩ := jmp r1 r2 r3 k (.inl rfl)
    obtain rfl := q4 rfl
    subst r2; subst q2
    have s1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address (.afterJump i) = Stp ((run p z h).stage j) r.address (.beforeJump i) + 1 := D.adms.1.mono fun j hA => after_eq (h := h) (des (S := (run p z h).stage j) hA r1 r3)
    have s1' : ∀ᶠ j in atTop, Stp ((run p' z' h').stage j) r'.address (.afterJump i) = Stp ((run p' z' h').stage j) r'.address (.beforeJump i) + 1 := D.adms.2.mono fun j hA => after_eq (h := h') (des (S := (run p' z' h').stage j) hA q1 q3)
    have l1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address (.afterJump i) ≤ Stp ((run p z h).stage j) r.address u := (s1.and e2).mono fun j h => by omega
    have l0 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address (.beforeJump i) ≤ Stp ((run p z h).stage j) r.address (.afterJump i) := s1.mono fun j h => by omega
    have l1' := ((D.order ta b).and l1).mono fun j h => h.1.1 h.2
    have l0' := ((D.order tb ta).and l0).mono fun j h => h.1.1 h.2
    -- in x the value before the jump is at most the minimum from after the jump on
    have m1 : ∀ᶠ j in atTop, (run p z h).low r.address (.beforeJump i) (.afterJump i) s j = (run p z h).low r.address (.beforeJump i) (.beforeJump i) s j ∧
        (run p z h).low r.address (.beforeJump i) (.beforeJump i) s j ≤ (run p z h).low r.address (.afterJump i) u s j ∧ (run p z h).low r.address (.afterJump i) u s j ≤ (run p z h).low r.address (.afterJump i) (.afterJump i) s j := by
      filter_upwards [he, l1, l0, s1] with j w1 w2 w3 w4
      have := low_cut (A := run p z h) (s := s) (j := j) w3 w2
      have t2 := low_cut (A := run p z h) (s := s) (j := j) (le_refl (Stp ((run p z h).stage j) r.address (.afterJump i))) w2
      have t3 : (run p z h).low r.address (.beforeJump i) (.afterJump i) s j = min ((run p z h).low r.address (.beforeJump i) (.beforeJump i) s j) ((run p z h).low r.address (.afterJump i) (.afterJump i) s j) := low_pair w4
      omega
    have fin : ∀ᶠ j in atTop, (run p' z' h').low r'.address (.beforeJump i) (.beforeJump i) s j ≤ (run p' z' h').low r'.address (.afterJump i) u' s j := by
      rcases sharp_low D.one N1 tb.cut ta.cut ta.cut b.cut s l0 l1 with f | f | f
      · rcases order_or D.one N1 b.cut ta.cut with g | g
        · have g := (g.and l1).mono fun j h => le_antisymm h.1 h.2
          have := D.still r1 q1 r3 q3 mv (s := s) (by
            filter_upwards [m1, f, g] with j w1 w2 w3
            have := low_flat' (A := run p z h) (t := .afterJump i) (s := s) w3
            omega)
          filter_upwards [this, g, D.order ta b, D.order b ta] with j w1 w2 w3 w4
          rw [low_flat' (A := run p' z' h') (le_antisymm (w4.1 w2.le) (w3.1 w2.ge)), w1]
        · exact (tie_mid D.one N1 tb.cut ta.cut b.cut s (s1.mono fun j h => by omega) g f).elim
      · filter_upwards [D.far_low s ho tb ta ta b ta l0 (rf _) (rf _) l1 f, s1', l1'] with j w1 w2 w3
        have t2 := low_cut (A := run p' z' h') (s := s) (j := j) (le_refl (Stp ((run p' z' h').stage j) r'.address (.afterJump i))) w3
        have t3 : (run p' z' h').low r'.address (.beforeJump i) (.afterJump i) s j = _ := low_pair (A := run p' z' h') w2
        omega
      · obtain ⟨j, w1, w2⟩ := ((f.ne D.one).and m1).exists; omega
    filter_upwards [fin, l1', l0', s1'] with j w1 w2 w3 w4
    have := low_cut (A := run p' z' h') (s := s) (j := j) w3 w2
    have t2 := low_cut (A := run p' z' h') (s := s) (j := j) (le_refl (Stp ((run p' z' h').stage j) r'.address (.afterJump i))) w2
    have t3 : (run p' z' h').low r'.address (.beforeJump i) (.afterJump i) s j = _ := low_pair (A := run p' z' h') w4
    omega
  rcases order_or D.one N1 b.cut k.cut with e2 | e2
  swap
  · exact (tie_mid D.one N1 a.cut k.cut b.cut s e1 e2 he).elim
  · -- u = c
    have e2 := (h2.and e2).mono fun j h => le_antisymm h.2 h.1
    have e2' : ∀ᶠ j in atTop, Stp ((run p' z' h').stage j) n' u' = Stp ((run p' z' h').stage j) n' c' := by
      filter_upwards [e2, D.order b k, D.order k b] with j q1 q2 q3
      exact le_antisymm (q2.1 q1.le) (q3.1 q1.ge)
    suffices ∀ᶠ j in atTop, (run p' z' h').low n' t' c' s j = (run p' z' h').low n' c' c' s j by
      filter_upwards [this, e2'] with j q1 q2
      rw [low_flat' q2, q1]
    have he : ∀ᶠ j in atTop, (run p z h).low n t c s j = (run p z h).low n c c s j := by
      filter_upwards [he, e2] with j q1 q2
      rw [q1, low_flat' q2]
    obtain ⟨i, r, r1, r2, r3, rfl, mv⟩ := tie_after D.one N1 a.cut k.cut s e1 he
    obtain ⟨r', q1, q2, q3, -, q4, tb, ta⟩ := jmp r1 r2 r3 k (.inr rfl)
    obtain rfl := q4 rfl
    subst r2; subst q2
    have s1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address (.afterJump i) = Stp ((run p z h).stage j) r.address (.beforeJump i) + 1 := D.adms.1.mono fun j hA => after_eq (h := h) (des (S := (run p z h).stage j) hA r1 r3)
    have s1' : ∀ᶠ j in atTop, Stp ((run p' z' h').stage j) r'.address (.afterJump i) = Stp ((run p' z' h').stage j) r'.address (.beforeJump i) + 1 := D.adms.2.mono fun j hA => after_eq (h := h') (des (S := (run p' z' h').stage j) hA q1 q3)
    have l1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address t ≤ Stp ((run p z h).stage j) r.address (.beforeJump i) := (s1.and e1).mono fun j h => by omega
    have l0 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) r.address (.beforeJump i) ≤ Stp ((run p z h).stage j) r.address (.afterJump i) := s1.mono fun j h => by omega
    have l1' := ((D.order a tb).and l1).mono fun j h => h.1.1 h.2
    have l0' := ((D.order tb ta).and l0).mono fun j h => h.1.1 h.2
    have m1 : ∀ᶠ j in atTop, (run p z h).low r.address (.beforeJump i) (.afterJump i) s j = (run p z h).low r.address (.afterJump i) (.afterJump i) s j ∧
        (run p z h).low r.address (.afterJump i) (.afterJump i) s j ≤ (run p z h).low r.address t (.beforeJump i) s j ∧ (run p z h).low r.address t (.beforeJump i) s j ≤ (run p z h).low r.address (.beforeJump i) (.beforeJump i) s j := by
      filter_upwards [he, l1, l0, s1] with j w1 w2 w3 w4
      have := low_cut (A := run p z h) (s := s) (j := j) w2 w3
      have t2 := low_cut (A := run p z h) (s := s) (j := j) w2 (le_refl (Stp ((run p z h).stage j) r.address (.beforeJump i)))
      have t3 : (run p z h).low r.address (.beforeJump i) (.afterJump i) s j = _ := low_pair w4
      omega
    have fin : ∀ᶠ j in atTop, (run p' z' h').low r'.address (.afterJump i) (.afterJump i) s j ≤ (run p' z' h').low r'.address t' (.beforeJump i) s j := by
      rcases sharp_low D.one N1 tb.cut ta.cut a.cut tb.cut s l0 l1 with f | f | f
      · rcases order_or D.one N1 tb.cut a.cut with g | g
        · have g := (g.and l1).mono fun j h => le_antisymm h.2 h.1
          have := D.still r1 q1 r3 q3 mv (s := s) (by
            filter_upwards [m1, f, g] with j w1 w2 w3
            have := low_flat (A := run p z h) (u := .beforeJump i) (s := s) w3
            omega)
          filter_upwards [this, g, D.order a tb, D.order tb a] with j w1 w2 w3 w4
          rw [low_flat (A := run p' z' h') (le_antisymm (w3.1 w2.le) (w4.1 w2.ge)), w1]
        · exact (tie_mid D.one N1 a.cut tb.cut ta.cut s g (s1.mono fun j h => by omega) (f.mono fun _ h => h.symm)).elim
      · filter_upwards [D.far_low s ho tb ta a tb tb (rf _) l0 l1 (rf _) f, s1', l1'] with j w1 w2 w3
        have t2 := low_cut (A := run p' z' h') (s := s) (j := j) w3 (le_refl (Stp ((run p' z' h').stage j) r'.address (.beforeJump i)))
        have t3 : (run p' z' h').low r'.address (.beforeJump i) (.afterJump i) s j = _ := low_pair (A := run p' z' h') w2
        omega
      · obtain ⟨j, w1, w2⟩ := ((f.ne D.one).and m1).exists; omega
    filter_upwards [fin, l1', l0', s1'] with j w1 w2 w3 w4
    have := low_cut (A := run p' z' h') (s := s) (j := j) w2 w3
    have t2 := low_cut (A := run p' z' h') (s := s) (j := j) w2 (le_refl (Stp ((run p' z' h').stage j) r'.address (.beforeJump i)))
    have t3 : (run p' z' h').low r'.address (.beforeJump i) (.afterJump i) s j = _ := low_pair (A := run p' z' h') w4
    omega
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.abut
