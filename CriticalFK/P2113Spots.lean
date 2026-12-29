import CriticalFK.P2113Slice

/-! P2113: **every marked place is one pair of readings of the two runs** (`Duo.spots`), by induction over the names of the places. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069 P1153 P1374 P1513

/-- The cut at which a height is read. -/
def tickOf : Spot → Tick
  | .low _ _ _ v => v
  | .slice i _ => .last i
  | .stay u _ => u
  | _ => .start

theorem tick_read {S : Stage} {q n s t y} (H : Reads S q n (.side s t) y) : t = tickOf q := by cases H <;> rfl

theorem Rises.less {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y} (H : Rises P y) : Rises P fun j => y j - 1 := by
  obtain ⟨δ, h1, h2⟩ := H
  refine ⟨δ / 2, half_pos h1, ?_⟩
  filter_upwards [h2, (hP.const_mul_atTop (half_pos h1)).eventually_ge_atTop 1] with j a b
  push_cast; linarith

theorem Rises.mono {P : ℕ → ℝ} {y y'} (H : Rises P y) (h : ∀ᶠ j in atTop, y j ≤ y' j) : Rises P y' := by
  obtain ⟨δ, h1, h2⟩ := H
  exact ⟨δ, h1, by filter_upwards [h2, h] with j a b using a.trans (by exact_mod_cast b)⟩

section duo
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}
variable (D : Duo p z h p' z' h')
include D

theorem Duo.jump_side {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hj : r.isJump = true) :
    ∃ s : F14.Side, (∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p.finite j z.1) (p.scale j) h z.2 r.address i w e → e.step.side = s) ∧
      ∀ᶠ j in atTop, ∀ w e, P965.jumpAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address i w e → e.step.side = s := by
  have hj' : r'.isJump = true := (P2111.same_jump' (D.form.form _ _ _ h1 h2).1).trans hj
  obtain ⟨s, hs⟩ := D.one.sides h1 hj
  refine ⟨s, ?_, ?_⟩
  · filter_upwards [hs, D.one.site.adm] with j hs hA w e k1
    obtain ⟨w', e', k3, k4, -⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    obtain ⟨-, rfl⟩ := jump_unique k1 k3
    exact hs _ k4
  · filter_upwards [hs, D.one.site.adm, D.two.site.adm, D.link.side h1 h2 hj hj'] with j hs hA hA' hS w e k1
    obtain ⟨w', e', k3, k4, -⟩ := jump_data (S := (run p' z' h').stage j) hA' h2 hj'
    obtain ⟨-, rfl⟩ := jump_unique k1 k3
    obtain ⟨w₁, e₁, -, k5, -⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    rw [k4, k5] at hS
    have hS : e₁.step.side = e.step.side := Option.some.inj hS
    exact hS ▸ hs _ k5

/-- Which callers are cut off at a designated jump is settled, and the same in both runs. -/
theorem Duo.settle {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hj : r.isJump = true) {n n'} (hn : Name h h' n n')
    (H : ∃ᶠ j in atTop, ∃ w e, P965.BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e) :
    (∀ᶠ j in atTop, ∃ w e, P965.BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e) ∧ ∀ᶠ j in atTop, ∃ w e, P965.BornAt (p'.finite j z'.1) (p'.scale j) h' z'.2 r'.address n' i w e := by
  have hj' : r'.isJump = true := (P2111.same_jump' (D.form.form _ _ _ h1 h2).1).trans hj
  have k1 := (D.one.kids h1 hj (D.caller hn).1).resolve_right fun h => by
    obtain ⟨j, a, b⟩ := (H.and_eventually h).exists
    exact b.1 a
  refine ⟨k1.mono fun j h => h.1, ((D.two.kids h2 hj' (D.caller hn).2).resolve_right fun hno => ?_).mono fun j h => h.1⟩
  obtain ⟨i₂, k, s, s', c1, c2, c3, e1, e2⟩ : ∃ (i₂ k : ℕ) (s s' : MosaicRequest), (mosaicRequests h)[i₂]? = some s ∧ (mosaicRequests h')[i₂]? = some s' ∧ k ≤ s.address.length ∧ n = s.address.take k ∧ n' = s'.address.take k := by
    rcases hn with ⟨rfl, rfl⟩ | ⟨i₂, k, s, s', c1, c2, c3, -, e1, e2⟩
    · exact ⟨i, 0, r, r', h1, h2, Nat.zero_le _, rfl, rfl⟩
    · exact ⟨i₂, k, s, s', c1, c2, c3, e1, e2⟩
  subst e1 e2
  obtain ⟨j, a, b, c⟩ := (k1.and (hno.and D.walk)).exists
  exact b.2 ((c.born i r i₂ s s' k h1 hj c1 c2 c3).1 a.2)

theorem Duo.bridge {i : ℕ} {r r' : MosaicRequest} (h1 : (mosaicRequests h)[i]? = some r) (h2 : (mosaicRequests h')[i]? = some r') (hj : r.isJump = true) {n n'} (hn : Name h h' n n')
    (H : ∃ᶠ j in atTop, ∃ w e s k, P965.BornAt (p.finite j z.1) (p.scale j) h z.2 r.address n i w e ∧ e.step = .bridge s k) :
    (run p z h).Bridge i r.address n ∧ (run p' z' h').Bridge i r'.address n' := by
  have hf := (D.form.form _ _ _ h1 h2).1
  have hj' : r'.isJump = true := (P2111.same_jump' hf).trans hj
  have hr : P865.isRing r = false := by
    obtain ⟨j, ⟨w, e, s, k, a, b⟩, hA⟩ := (H.and_eventually D.one.site.adm).exists
    obtain ⟨w', e', k3, -, -, -, k4 | ⟨s', runs, k4, -⟩⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    · exact k4.2
    · obtain ⟨-, rfl⟩ := jump_unique a.1 k3
      rw [b] at k4; cases k4
  have hr' : P865.isRing r' = false := by cases r <;> cases r' <;> first | rfl | exact hf.elim | cases hr
  obtain ⟨b1, b2⟩ := D.settle h1 h2 hj hn (H.mono fun j ⟨w, e, s, k, a, _⟩ => ⟨w, e, a⟩)
  refine ⟨⟨⟨r, h1, rfl, hj⟩, ?_⟩, ⟨r', h2, rfl, hj'⟩, ?_⟩
  · filter_upwards [b1, D.one.site.adm] with j ⟨w, e, a⟩ hA
    obtain ⟨w', e', k3, -, -, -, ⟨⟨s, k, k4⟩, -⟩ | ⟨s', runs, -, k4⟩⟩ := jump_data (S := (run p z h).stage j) hA h1 hj
    · obtain ⟨-, rfl⟩ := jump_unique a.1 k3
      exact ⟨w, e, s, k, a, k4⟩
    · rw [hr] at k4; cases k4
  · filter_upwards [b2, D.two.site.adm] with j ⟨w, e, a⟩ hA
    obtain ⟨w', e', k3, -, -, -, ⟨⟨s, k, k4⟩, -⟩ | ⟨s', runs, -, k4⟩⟩ := jump_data (S := (run p' z' h').stage j) hA h2 hj'
    · obtain ⟨-, rfl⟩ := jump_unique a.1 k3
      exact ⟨w, e, s, k, a, k4⟩
    · rw [hr'] at k4; cases k4

/-- **Ends of a slice of the central ring**, on the rims of the two roots. -/
theorem Duo.central_pair {i : ℕ} {t u t' u'} (h1 : (mosaicRequests h)[i]? = some (.central t u)) (h2 : (mosaicRequests h')[i]? = some (.central t' u')) (b : Bool) :
    (∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') [] [] y y' ∧ ∀ᶠ j in atTop, ((((run p z h).stage j).slice i b : ℕ) : ℤ) = y j ∧ ((((run p' z' h').stage j).slice i b : ℕ) : ℤ) = y' j) ∧
    (Name h h' [0] [0] → ∃ y y', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') [0] [0] y y' ∧ ∀ᶠ j in atTop,
      (palmRed (p.finite j z.1) - innerBefore (centralPanel (p.finite j z.1)) (((run p z h).stage j).slice i b) : ℤ) = y j ∧
      (palmRed (p'.finite j z'.1) - innerBefore (centralPanel (p'.finite j z'.1)) (((run p' z' h').stage j).slice i b) : ℤ) = y' j) := by
  have hc : P1681.Cuts (.central t u) := .inl ⟨_, _, rfl⟩
  have hc' : P1681.Cuts (.central t' u') := .inl ⟨_, _, rfl⟩
  have e1 : ∀ᶠ j in atTop, ((run p z h).stage j).slice i b = P1681.ringNum (p.finite j z.1) (p.scale j) h z.2 false i ((run p z h).cut i b) :=
    D.one.site.adm.mono fun j hA => Nat.cast_injective (R := ℤ) (slice_ring (A := run p z h) hA h1 hc b)
  have e2 : ∀ᶠ j in atTop, ((run p' z' h').stage j).slice i b = P1681.ringNum (p'.finite j z'.1) (p'.scale j) h' z'.2 false i ((run p' z' h').cut i b) :=
    D.two.site.adm.mono fun j hA => Nat.cast_injective (R := ℤ) (slice_ring (A := run p' z' h') hA h2 hc' b)
  have c1 := palm_blue D.one.site.ready
  have c2 := palm_blue D.two.site.ready
  have zero : ∀ {k : ℕ+} {M : ST1.Decorated k} (q : RingPanel M), innerBefore q 0 = 0 := fun q => by simp [innerBefore]
  have R1 := P1681.Reach.root (p := p) (ω := z.1) h1
  have R2 := P1681.Reach.root (p := p') (ω := z'.1) h2
  have T1 := (cut_time D.one h1 hc b).1
  have T2 := (cut_time D.two h2 hc' b).1
  rcases D.cut_cases h1 h2 hc b with ⟨a, a'⟩ | ⟨a, a'⟩ | ⟨a, a'⟩
  · refine ⟨⟨_, _, .const _ _ 0, ?_⟩, fun hn => ⟨_, _, D.rims hn, ?_⟩⟩
    · filter_upwards [e1, e2] with j q1 q2
      rw [q1, q2, a, a', num_start, num_start]; exact ⟨rfl, rfl⟩
    · filter_upwards [e1, e2, c1, c2] with j q1 q2 q3 q4
      rw [q1, q2, a, a', num_start, num_start, zero, zero]
      exact ⟨by rw [← q3.2.1]; exact sub_zero _, by rw [← q4.2.1]; exact sub_zero _⟩
  · refine ⟨⟨_, _, D.rims (.inl ⟨rfl, rfl⟩), ?_⟩, fun hn => ⟨_, _, .const _ _ 0, ?_⟩⟩
    · filter_upwards [e1, e2, c1, c2] with j q1 q2 q3 q4
      rw [q1, q2, a, a', num_stop, num_stop, P1681.ringLen_central h1, P1681.ringLen_central h2]
      exact ⟨q3.1.symm, q4.1.symm⟩
    · filter_upwards [e1, e2, c1, c2] with j q1 q2 q3 q4
      rw [q1, q2, a, a', num_stop, num_stop, P1681.ringLen_central h1, P1681.ringLen_central h2, q3.2.2, q4.2.2]
      exact ⟨sub_self _, sub_self _⟩
  · refine ⟨⟨_, _, .ring (b := false) (i := i) (e := b) ⟨⟨⟨_, h1, hc, T1⟩, a, R1.1⟩, ⟨_, h2, hc', T2⟩, a', R2.1⟩, ?_⟩,
      fun hn => ⟨_, _, (D.rims hn).sub (.ring (b := true) (i := i) (e := b) ⟨⟨⟨_, h1, hc, T1⟩, a, R1.2⟩, ⟨_, h2, hc', T2⟩, a', R2.2⟩), ?_⟩⟩
    · filter_upwards [e1, e2] with j q1 q2
      exact ⟨congrArg Nat.cast q1, congrArg Nat.cast q2⟩
    · filter_upwards [e1, e2, c1, c2] with j q1 q2 q3 q4
      constructor
      · rw [q1, ← q3.2.1]
        refine congrArg (rimLen (p.finite j z.1) [0] - ·) (congrArg Nat.cast (Eq.trans ?_ (show P1681.ringNum (p.finite j z.1) (p.scale j) h z.2 true i ((run p z h).cut i b) = _ from P1681.ringNum_central h1).symm))
        simp only [P1681.ringNum, Bool.false_eq_true, ite_false, P1681.ringLen_central h1]
      · rw [q2, ← q4.2.1]
        refine congrArg (rimLen (p'.finite j z'.1) [0] - ·) (congrArg Nat.cast (Eq.trans ?_ (show P1681.ringNum (p'.finite j z'.1) (p'.scale j) h' z'.2 true i ((run p' z' h').cut i b) = _ from P1681.ringNum_central h2).symm))
        simp only [P1681.ringNum, Bool.false_eq_true, ite_false, P1681.ringLen_central h2]

omit D in
/-- A tick of both callers is a cut with one name. -/
theorem twin_tick {n n' τ j} (H : ((run p z h).stage j).IsTick n τ) (H' : ((run p' z' h').stage j).IsTick n' τ) : ∃ t t', TwinCut h h' n n' t t' ∧ (∀ j, Adms ((run p z h).stage j) → ((run p z h).stage j).tick τ = Stp ((run p z h).stage j) n t) ∧
    ∀ j, Adms ((run p' z' h').stage j) → ((run p' z' h').stage j).tick τ = Stp ((run p' z' h').stage j) n' t' := by
  cases τ with
  | start => exact ⟨_, _, .start, fun _ _ => rfl, fun _ _ => rfl⟩
  | first i =>
    obtain ⟨r, a, rfl, c⟩ := H
    obtain ⟨r', a', rfl, c'⟩ := H'
    exact ⟨_, _, .first a a' rfl rfl c c', fun j hA => (first_eq (S := (run p z h).stage j) hA a).1, fun j hA => (first_eq (S := (run p' z' h').stage j) hA a').1⟩
  | last i =>
    obtain ⟨r, a, rfl, c⟩ := H
    obtain ⟨r', a', rfl, c'⟩ := H'
    exact ⟨_, _, .last a a' rfl rfl c c', fun j hA => (first_eq (S := (run p z h).stage j) hA a).2, fun j hA => (first_eq (S := (run p' z' h').stage j) hA a').2⟩

/-- **Places of the rim on the sides at the start.** -/
theorem Duo.fall {q : Spot} {n n' y y'} (hn : Name h h' n n') (H : Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' y y') (T : Twin (run p z h).stage (run p' z' h').stage q .rim n n' y y') (hq : q ≠ .loose)
    (hQ : ∀ j, ((run p z h).stage j).Explored n ∧ ((run p' z' h').stage j).Explored n') (s : F14.Side) :
    ∃ r r', Both (run p z h) (run p' z' h') (Rings p z h p' z' h') n n' r r' ∧ Twin (run p z h).stage (run p' z' h').stage (.fall s q) (.side s .start) n n' r r' := by
  obtain ⟨N1, N2⟩ := D.caller hn
  obtain ⟨t, t', Ht, ht⟩ := D.target hn hQ
  have T' : Twin (run p z h).stage (run p' z' h').stage .target .rim n n' t t' := ht.mono fun j hj v w a b => by cases a; cases b; exact hj
  have P1 := D.one.site.ready.base.scale
  let Q : ℕ → Prop := fun j => ∃ v w, Reads ((run p z h).stage j) q n .rim v ∧ Reads ((run p' z' h').stage j) q n' .rim w
  have F1 : ∀ᶠ j in atTop, Q j → (-1 ≤ y j ∧ y j ≤ (run p z h).rim n j) ∧ 0 ≤ t j ∧ t j < (run p z h).rim n j := by
    filter_upwards [T, ht, range D.one N1 q, rim_ev D.one.site.ready N1, (D.long hn 0).1] with j a b c d e ⟨v, w, k1, k2⟩
    obtain ⟨rfl, -⟩ := a v w k1 k2
    refine ⟨c _ k1, ?_⟩
    rw [← b.1, d.2]; exact ⟨Int.emod_nonneg _ e.ne', Int.emod_lt_of_pos _ e⟩
  have F2 : ∀ᶠ j in atTop, Q j → (-1 ≤ y' j ∧ y' j ≤ (run p' z' h').rim n' j) ∧ 0 ≤ t' j ∧ t' j < (run p' z' h').rim n' j := by
    filter_upwards [T, ht, range D.two N2 q, rim_ev D.two.site.ready N2, (D.long hn 0).2] with j a b c d e ⟨v, w, k1, k2⟩
    obtain ⟨-, rfl⟩ := a v w k1 k2
    refine ⟨c _ k2, ?_⟩
    rw [← b.2, d.2]; exact ⟨Int.emod_nonneg _ e.ne', Int.emod_lt_of_pos _ e⟩
  -- the order against the target
  have L : Rises p.scale (fun j => t j - y j) → ∀ᶠ j in atTop, Q j → y' j < t' j := fun hz => by
    filter_upwards [D.before hn hq (by simp) T T' hz, T, ht] with j a b c ⟨v, w, k1, k2⟩
    have := a _ _ _ _ k1 (.target (hQ j).1) k2 (.target (hQ j).2)
    rw [(b v w k1 k2).2] at this
    exact this.trans_eq c.2
  have G : Rises p.scale (fun j => y j - t j) → ∀ᶠ j in atTop, Q j → t' j < y' j := fun hz => by
    filter_upwards [D.before hn (by simp) hq T' T hz, T, ht] with j a b c ⟨v, w, k1, k2⟩
    have := a _ _ _ _ (.target (hQ j).1) k1 (.target (hQ j).2) k2
    rw [(b v w k1 k2).2] at this
    exact c.2.symm.trans_lt this
  cases s with
  | left =>
    obtain ⟨r, r', a, b⟩ := D.wrap hn ((Ht.sub (.const n n' 1)).sub H) Q (F1.mono fun j f q => by have := f q; omega) (F2.mono fun j f q => by have := f q; omega)
      (fun hz => (L (hz.mono (.of_forall fun j => by omega))).mono fun j f q => by have := f q; omega)
      (fun hz => (G ((hz.less P1).mono (.of_forall fun j => by omega))).mono fun j f q => by have := f q; omega)
    refine ⟨r, r', a, ?_⟩
    filter_upwards [b, T, ht] with j b T ht v w k1 k2
    cases k1 with | fall_left e1 q1 =>
    cases k2 with | fall_left e2 q2 =>
    obtain ⟨rfl, rfl⟩ := T _ _ q1 q2
    have := b ⟨_, _, q1, q2⟩
    rw [← ht.1, ← ht.2] at this
    exact this
  | right =>
    obtain ⟨r, r', a, b⟩ := D.wrap hn ((H.sub Ht).sub (.const n n' 1)) Q (F1.mono fun j f q => by have := f q; omega) (F2.mono fun j f q => by have := f q; omega)
      (fun hz => (G (hz.mono (.of_forall fun j => by omega))).mono fun j f q => by have := f q; omega)
      (fun hz => (L ((hz.less P1).mono (.of_forall fun j => by omega))).mono fun j f q => by have := f q; omega)
    refine ⟨r, r', a, ?_⟩
    filter_upwards [b, T, ht] with j b T ht v w k1 k2
    cases k1 with | fall_right e1 q1 =>
    cases k2 with | fall_right e2 q2 =>
    obtain ⟨rfl, rfl⟩ := T _ _ q1 q2
    have := b ⟨_, _, q1, q2⟩
    rw [← ht.1, ← ht.2] at this
    exact this
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.fall
#print axioms CriticalFK.P2113.Duo.central_pair
#print axioms CriticalFK.P2113.Duo.bridge
