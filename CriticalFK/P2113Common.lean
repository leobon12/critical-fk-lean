import CriticalFK.P2113Tie

/-! P2113: the link of the runs of x and y from the relations `Clock`, `Walk` and `FarOrder`. New is the clause `lows`: two side minima of a caller are equal in x iff they are equal in y. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2113
open I01 S08 P965 P1645 P1995 P2069

variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {p : PrimaryData Ω} {z : Ω × MosaicMarks} {h : ℕ} {p' : PrimaryData Ω'} {z' : Ω' × MosaicMarks} {h' : ℕ}

section duo
variable (D : Duo p z h p' z' h')
include D

/-- Two windows with a common step c. -/
theorem Duo.common {n n' t t' u u' v v' w w' c c'} (s) (hn : Name h h' n n') (ho : Opened h h' n n') (a : TwinCut h h' n n' t t') (b : TwinCut h h' n n' u u') (a₁ : TwinCut h h' n n' v v') (b₁ : TwinCut h h' n n' w w')
    (k : TwinCut h h' n n' c c') (h1 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n c) (h2 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n u)
    (h3 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n v ≤ Stp ((run p z h).stage j) n c) (h4 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n w) :
    ∀ᶠ j in atTop, ((run p z h).low n t u s j = (run p z h).low n v w s j ↔ (run p' z' h').low n' t' u' s j = (run p' z' h').low n' v' w' s j) := by
  have rf : ∀ c, ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n c := fun c => .of_forall fun _ => le_rfl
  have N1 := (D.caller hn).1
  -- two windows which abut at a cut compare in the same way
  have key : ∀ {x x' y y' e e'}, TwinCut h h' n n' x x' → TwinCut h h' n n' e e' → TwinCut h h' n n' y y' → (∀ᶠ j in atTop, Stp ((run p z h).stage j) n x ≤ Stp ((run p z h).stage j) n e) →
      (∀ᶠ j in atTop, Stp ((run p z h).stage j) n e ≤ Stp ((run p z h).stage j) n y) → ∀ᶠ j in atTop,
        ((run p z h).low n x e s j ≤ (run p z h).low n e y s j ↔ (run p' z' h').low n' x' e' s j ≤ (run p' z' h').low n' e' y' s j) ∧
        ((run p z h).low n e y s j ≤ (run p z h).low n x e s j ↔ (run p' z' h').low n' e' y' s j ≤ (run p' z' h').low n' x' e' s j) := by
    intro x x' y y' e e' X E Y q1 q2
    rcases sharp_low D.one N1 X.cut E.cut E.cut Y.cut s q1 q2 with f | f | f
    · filter_upwards [f, D.abut s hn ho X E Y q1 q2 f] with j w1 w2
      rw [w1, w2]; exact ⟨iff_of_true le_rfl le_rfl, iff_of_true le_rfl le_rfl⟩
    · filter_upwards [f.ne D.one, D.far_low s ho X E E Y E q1 (rf _) (rf _) q2 f] with j w1 w2
      omega
    · filter_upwards [f.ne D.one, D.far_low s ho E Y X E E (rf _) q2 q1 (rf _) f] with j w1 w2
      omega
  -- two windows which end, or begin, at the cut
  have back : ∀ᶠ j in atTop, ((run p z h).low n t c s j ≤ (run p z h).low n v c s j ↔ (run p' z' h').low n' t' c' s j ≤ (run p' z' h').low n' v' c' s j) ∧
      ((run p z h).low n v c s j ≤ (run p z h).low n t c s j ↔ (run p' z' h').low n' v' c' s j ≤ (run p' z' h').low n' t' c' s j) := by
    rcases order_or D.one N1 a.cut a₁.cut with o | o
    · filter_upwards [key a a₁ k o h3, o, h3, D.order a a₁, D.order a₁ k] with j w1 w2 w3 w4 w5
      have e1 := low_cut (A := run p z h) (s := s) w2 w3
      have e2 := low_cut (A := run p' z' h') (s := s) (w4.1 w2) (w5.1 w3)
      omega
    · filter_upwards [key a₁ a k (o.mono fun _ h => h.le) h1, o, h1, D.order a₁ a, D.order a k] with j w1 w2 w3 w4 w5
      have e1 := low_cut (A := run p z h) (s := s) w2.le w3
      have e2 := low_cut (A := run p' z' h') (s := s) (w4.1 w2.le) (w5.1 w3)
      omega
  have fwd : ∀ᶠ j in atTop, ((run p z h).low n c u s j ≤ (run p z h).low n c w s j ↔ (run p' z' h').low n' c' u' s j ≤ (run p' z' h').low n' c' w' s j) ∧
      ((run p z h).low n c w s j ≤ (run p z h).low n c u s j ↔ (run p' z' h').low n' c' w' s j ≤ (run p' z' h').low n' c' u' s j) := by
    rcases order_or D.one N1 b.cut b₁.cut with o | o
    · filter_upwards [key k b b₁ h2 o, o, h2, D.order b b₁, D.order k b] with j w1 w2 w3 w4 w5
      have e1 := low_cut (A := run p z h) (s := s) w3 w2
      have e2 := low_cut (A := run p' z' h') (s := s) (w5.1 w3) (w4.1 w2)
      omega
    · filter_upwards [key k b₁ b h4 (o.mono fun _ h => h.le), o, h4, D.order b₁ b, D.order k b₁] with j w1 w2 w3 w4 w5
      have e1 := low_cut (A := run p z h) (s := s) w3 w2.le
      have e2 := low_cut (A := run p' z' h') (s := s) (w5.1 w3) (w4.1 w2.le)
      omega
  filter_upwards [back, fwd, key a k b₁ h1 h4, key a₁ k b h3 h2, h1.and h2, h3.and h4, (D.order a k).and (D.order k b), (D.order a₁ k).and (D.order k b₁)] with j w1 w2 w3 w4 w5 w6 w7 w8
  have e1 := low_cut (A := run p z h) (s := s) w5.1 w5.2
  have e2 := low_cut (A := run p z h) (s := s) w6.1 w6.2
  have e3 := low_cut (A := run p' z' h') (s := s) (w7.1.1 w5.1) (w7.2.1 w5.2)
  have e4 := low_cut (A := run p' z' h') (s := s) (w8.1.1 w6.1) (w8.2.1 w6.2)
  rw [e1, e2, e3, e4]
  omega

/-- **Equal side minima are equal in both runs.** -/
theorem Duo.lows {n n' t t' u u' v v' w w'} (s) (hn : Name h h' n n') (ho : Opened h h' n n') (a : TwinCut h h' n n' t t') (b : TwinCut h h' n n' u u') (a₁ : TwinCut h h' n n' v v') (b₁ : TwinCut h h' n n' w w') :
    ∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u → Stp ((run p z h).stage j) n v ≤ Stp ((run p z h).stage j) n w →
      ((run p z h).low n t u s j = (run p z h).low n v w s j ↔ (run p' z' h').low n' t' u' s j = (run p' z' h').low n' v' w' s j) := by
  have N1 := (D.caller hn).1
  have N2 := (D.caller hn).2
  have rf : ∀ c, ∀ᶠ j in atTop, Stp ((run p z h).stage j) n c ≤ Stp ((run p z h).stage j) n c := fun c => .of_forall fun _ => le_rfl
  rcases order_or D.one N1 a.cut b.cut with h1 | h1
  swap
  · exact h1.mono fun j h1 h2 => absurd h2 (not_le.2 h1)
  rcases order_or D.one N1 a₁.cut b₁.cut with h2 | h2
  swap
  · exact h2.mono fun j h1 _ h2 => absurd h2 (not_le.2 h1)
  suffices ∀ᶠ j in atTop, ((run p z h).low n t u s j = (run p z h).low n v w s j ↔ (run p' z' h').low n' t' u' s j = (run p' z' h').low n' v' w' s j) from this.mono fun _ h _ _ => h
  -- the second window begins later
  have key : ∀ {t t' u u' v v' w w'}, TwinCut h h' n n' t t' → TwinCut h h' n n' u u' → TwinCut h h' n n' v v' → TwinCut h h' n n' w w' →
      (∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n u) → (∀ᶠ j in atTop, Stp ((run p z h).stage j) n v ≤ Stp ((run p z h).stage j) n w) →
      (∀ᶠ j in atTop, Stp ((run p z h).stage j) n t ≤ Stp ((run p z h).stage j) n v) →
      ∀ᶠ j in atTop, ((run p z h).low n t u s j = (run p z h).low n v w s j ↔ (run p' z' h').low n' t' u' s j = (run p' z' h').low n' v' w' s j) := by
    intro t t' u u' v v' w w' a b a₁ b₁ h1 h2 h3
    rcases order_or D.one N1 a₁.cut b.cut with h4 | h4
    · exact D.common s hn ho a b a₁ b₁ a₁ h3 h4 (rf _) h2
    have h5 : ∀ᶠ j in atTop, Stp ((run p z h).stage j) n u ≤ Stp ((run p z h).stage j) n v := h4.mono fun _ h => h.le
    have c1 := D.common s hn ho a b b b b h1 (rf _) (rf _) (rf _)
    have c2 := D.common s hn ho b b b a₁ b (rf _) (rf _) (rf _) h5
    have c3 := D.common s hn ho b a₁ a₁ a₁ a₁ h5 (rf _) (rf _) (rf _)
    have c4 := D.common s hn ho a₁ a₁ a₁ b₁ a₁ (rf _) (rf _) (rf _) h2
    have o1 := D.order a b
    have o2 := D.order a₁ b₁
    have o3 := D.order a₁ b
    have h1' := (o1.and h1).mono fun j h => h.1.1 h.2
    have h2' := (o2.and h2).mono fun j h => h.1.1 h.2
    have h4' : ∀ᶠ j in atTop, Stp ((run p' z' h').stage j) n' u' < Stp ((run p' z' h').stage j) n' v' := (o3.and h4).mono fun j h => not_le.1 fun k => absurd (h.1.2 k) (not_le.2 h.2)
    rcases sharp_low D.one N1 a.cut b.cut a₁.cut b₁.cut s h1 h2 with e1 | e1
    · filter_upwards [e1, chain D.one N1 a.cut b.cut a₁.cut b₁.cut s h1 h2 h4 e1, c1, c2, c3, c4] with j q0 ⟨q1, q2, q3, q4⟩ r1 r2 r3 r4
      exact iff_of_true q0 ((r1.1 q1).trans ((r2.1 q2).trans ((r3.1 q3).trans (r4.1 q4))))
    rcases sharp_low D.two N2 a.symm.cut b.symm.cut a₁.symm.cut b₁.symm.cut s h1' h2' with e2 | e2
    · filter_upwards [e2, chain D.two N2 a.symm.cut b.symm.cut a₁.symm.cut b₁.symm.cut s h1' h2' h4' e2, c1, c2, c3, c4] with j q0 ⟨q1, q2, q3, q4⟩ r1 r2 r3 r4
      exact iff_of_true ((r1.2 q1).trans ((r2.2 q2).trans ((r3.2 q3).trans (r4.2 q4)))) q0
    · have d1 : ∀ᶠ j in atTop, (run p z h).low n t u s j ≠ (run p z h).low n v w s j := e1.elim (fun h => (h.ne D.one).mono fun _ h => h.ne) fun h => (h.ne D.one).mono fun _ h => h.ne'
      have d2 : ∀ᶠ j in atTop, (run p' z' h').low n' t' u' s j ≠ (run p' z' h').low n' v' w' s j := e2.elim (fun h => (h.ne D.two).mono fun _ h => h.ne) fun h => (h.ne D.two).mono fun _ h => h.ne'
      exact (d1.and d2).mono fun j h => iff_of_false h.1 h.2
  rcases order_or D.one N1 a.cut a₁.cut with h3 | h3
  · exact key a b a₁ b₁ h1 h2 h3
  · exact (key a₁ b₁ a b h2 h1 (h3.mono fun _ h => h.le)).mono fun j h => ⟨fun q => (h.1 q.symm).symm, fun q => (h.2 q.symm).symm⟩

theorem Duo.link : Link (run p z h) (run p' z' h') where
  form := D.form
  adm := D.adms.1
  adm' := D.adms.2
  caller := D.caller
  order := D.order
  lows := D.lows
  fresh := by
    intro n n' hn
    rcases id hn with ⟨rfl, rfl⟩ | ⟨i, k, r, r', h1, h2, h3, h4, rfl, rfl⟩
    · have root : ∀ {x : PalmSample} {c}, mosaicCaller x [] = some c → P866.freshAt x [] = some true := fun {x c} hc => by
        obtain ⟨D, b, -, rfl⟩ := P964.root_call (.inl rfl) hc
        unfold P866.freshAt; rw [hc]; rfl
      filter_upwards [(D.caller hn).1, (D.caller hn).2] with j ⟨c, q1⟩ ⟨c', q2⟩
      exact (root q1).trans (root q2).symm
    · exact D.walk.mono fun j hj => hj.fresh i r r' k h1 h2 h3
  side := by
    intro i r r' h1 _ h3 _
    exact D.walk.mono fun j hj => hj.side i r h1 h3
  slices := by
    intro i i' r r' s s' e e' a b _ _ c d m k
    filter_upwards [D.walk, D.clock] with j h1 h2 h3
    exact ⟨(h1.ring i i' r r' a b (cuts_chunk c).1 (cuts_chunk d).1 m k h3).1, h2.slices i i' r r' a b (cuts_chunk c).1 (cuts_chunk d).1 m k h3 e e'⟩
end duo

end CriticalFK.P2113
#print axioms CriticalFK.P2113.Duo.link
