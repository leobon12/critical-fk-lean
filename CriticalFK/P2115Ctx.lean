import CriticalFK.P2115Birth

/-! P2115: the two sequences are a `Ctx`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {s s' : Bool × ℕ → ℕ}

/-- The roots, and children of readers. -/
theorem parent (hn : D.Cal n) : n = (fun _ => []) ∨ n = (fun _ => [0]) ∨ ∃ b, D.Rd b ∧ ∃ s, n = kid b s := by
  have hn' := hn
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  obtain ⟨r', hr'⟩ := partner false true hr
  have hl := (same_kind false true hr hr').1
  have rr : ∀ b, ∃ r, (mosaicRequests (D.A b).h)[i]? = some r ∧ k ≤ r.address.length := fun b => by cases b; exacts [⟨r, hr, hk⟩, ⟨r', hr', hl ▸ hk⟩]
  rcases k with _ | k
  · refine .inl (funext fun ⟨b, j⟩ => ?_)
    obtain ⟨u, hu, -⟩ := rr b
    rw [name_at, nm_eq hu]; rfl
  by_cases h : ∃ b, D.nm b i (k + 1) = [0]
  · obtain ⟨b, hb⟩ := h
    obtain ⟨u, hu, hu'⟩ := rr b
    have hk0 : k = 0 := by
      have := congrArg List.length ((nm_eq hu _).symm.trans hb)
      rw [List.length_take, min_eq_left hu'] at this; simpa using this
    subst hk0
    exact .inr (.inl (funext fun ⟨b', j⟩ => root_name b b' hu hu' hb))
  push Not at h
  have : ∀ b, ∃ c, D.nm b i (k + 1) = P873.child (D.nm b i k) c := fun b => by
    obtain ⟨u, hu, hu'⟩ := rr b
    obtain ⟨c, hc⟩ := P2110.take_child hu' (nm_eq hu _ ▸ h b)
    exact ⟨c, by rw [nm_eq hu, nm_eq hu, hc]⟩
  choose c hc using this
  have hb : D.Cal (D.name i k) := ⟨i, k, r, hr, by omega, rfl⟩
  have e : D.name i (k + 1) = kid (D.name i k) fun z => c z.1 := funext fun ⟨b, j⟩ => hc b
  obtain ⟨i', H, -⟩ := birth hb (e ▸ hn')
  exact .inr (.inr ⟨_, H.reader hb, _, e⟩)

/-- What a kid sees of the jump which cuts it off. -/
theorem born_ev (hn : D.Cal n) (hs : D.Cal (kid n s)) {i : ℕ} (H : D.Jmp n i) (hb : ∀ᶠ z in D.F, D.tick (.first i) z = birthStep (D.Z z).x (n z) (s z)) :
    ∀ᶠ z in D.F, ∃ y e, D.Ev n i z y e ∧ P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) (kid n s z) i y e ∧
      (mosaicTrace (D.Z z).x (n z))[birthStep (D.Z z).x (n z) (s z)]? = some e ∧ mosaicState (D.Z z).x (n z) (D.tick (.first i) z) = some y ∧
      mosaicState (D.Z z).x (n z) (D.tick (.last i) z) = some e.after ∧ IsPeelEvent (D.Z z).x.2.1 y e ∧ D.tick (.last i) z = D.tick (.first i) z + 1 := by
  filter_upwards [jump_ev hn H, hb, known hs] with z ⟨a1, a2, a3, c, y, e, a4, a5, a6, a7, a8, a9, a10⟩ h1 ⟨d, hd⟩
  obtain ⟨c', e', b1, b2, b3⟩ := P1647.birth_full (n := n z) (s := s z) hd
  cases a4.symm.trans b1
  have h2 := a9; rw [h1] at h2
  cases h2.symm.trans b2
  exact ⟨y, e, a6, ⟨a6, c, a4, by rw [← b3]; exact hd⟩, h2, a8, a10, a7, a1⟩

/-- **Births.** -/
theorem births (hn : D.Rd n) (hs : D.Cal (kid n s)) :
    (∀ᶠ z in D.F, ∃ e σ r, (mosaicTrace (D.Z z).x (n z))[birthStep (D.Z z).x (n z) (s z)]? = some e ∧ e.step = .face σ r) ∨
    ∃ t u σ, D.Cut n t ∧ D.Cut n u ∧ (∀ᶠ z in D.F, t z = birthStep (D.Z z).x (n z) (s z) ∧ u z = birthStep (D.Z z).x (n z) (s z) + 1 ∧
      ∃ e k, (mosaicTrace (D.Z z).x (n z))[birthStep (D.Z z).x (n z) (s z)]? = some e ∧ e.step = .bridge σ k) ∧
      ∀ y, D.HP n σ t y → (∀ᶠ z in D.F, (sideLen (D.Z z).x (n z) (u z) σ : ℤ) + 2 ≤ y z ∧ y z ≤ sideLen (D.Z z).x (n z) (t z) σ) →
        D.RP (kid n s) fun z => if σ = .left then sideLen (D.Z z).x (n z) (t z) σ - 1 - y z else y z - (sideLen (D.Z z).x (n z) (u z) σ + 2) := by
  obtain ⟨i, H, hb⟩ := birth hn.1 hs
  have B := born_ev hn.1 hs H hb
  obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests (D.A false).h)[i]? = some r := let ⟨r, h, _⟩ := H (false,0); ⟨r, h⟩
  rcases jump_kind hn.1 H hr with ⟨-, σ, K⟩ | ⟨-, σ, K⟩
  · refine .inl ?_
    filter_upwards [B, K] with z ⟨y, e, h1, _, h2, _⟩ h3
    obtain ⟨runs, h4, -⟩ := h3 y e h1
    exact ⟨e, σ, runs, h2, h4⟩
  refine .inr ⟨D.tick (.first i), D.tick (.last i), σ, H.cuts.1, H.cuts.2, ?_, fun y hy hb' => ?_⟩
  · filter_upwards [B, K, hb] with z ⟨y, e, h1, _, h2, _, _, _, h5⟩ h3 h4
    obtain ⟨k, h6⟩ := h3 y e h1
    exact ⟨h4, h5.trans (by rw [h4]), e, k, h2, h6⟩
  -- the lengths at the jump
  have G : ∀ᶠ z in D.F, ∃ y e k, P965.BornAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) (kid n s z) i y e ∧ e.step = .bridge σ k ∧
      (y.frame.sideList σ).length = sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ ∧
      sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ = sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + 2 + k ∧
      rimLen (D.Z z).x (kid n s z) = k := by
    filter_upwards [B, K, hb, alive hn.1, known hs] with z ⟨y, e, h1, h7, h2, h8, h9, h10, h5⟩ h3 h4 hA ⟨d, hd⟩
    obtain ⟨k, h6⟩ := h3 y e h1
    obtain ⟨e', c1, -, -, c2⟩ := child_rel hA ⟨d, hd⟩
    cases h2.symm.trans c1
    obtain ⟨d1, d2, d3, -⟩ := c2 σ k h6
    refine ⟨y, e, k, h7, h6, (sideLen_eq h8 σ).symm, ?_, ?_⟩
    · rw [h5, h4, d2]; omega
    · rw [rimLen, hd]; exact congrArg _ (d3 d hd)
  have hl : ∀ᶠ z in D.F, D.tick (.first i) z ≤ D.tick (.last i) z := B.mono fun z ⟨_, _, _, _, _, _, _, _, h⟩ => by omega
  have hL2 : D.HP n σ (D.tick (.first i)) fun z => (sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ : ℤ) := by
    refine hp_congr (hp_low hn H.cuts.1 H.cuts.2 hl σ).1 ?_
    filter_upwards [G, B] with z ⟨y, e, k, _, _, _, h1, _⟩ ⟨_, _, _, _, _, _, _, _, h2⟩
    have h1' := h1
    rw [h2] at h1'
    rw [h2, low_step (by omega)]
  have hL1 : D.HP n σ (D.tick (.first i)) fun z => (sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ : ℤ) := by
    refine hp_congr (hp_low hn H.cuts.1 H.cuts.1 (.of_forall fun _ => le_rfl) σ).1 (.of_forall fun z => ?_)
    rw [P965.low_self]
  have fin1 : ∀ d : ℤ, (∀ᶠ z in D.F, y z = sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ + d) →
      D.RP (kid n s) fun z => if σ = .left then sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ - 1 - y z else y z - (sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + 2) := by
    intro d hd
    cases σ
    · refine rp_congr (rp_const hs (-1 - d)) (hd.mono fun z h => ?_)
      rw [ite_eq_left rfl]; omega
    · refine rp_congr (rp_add (rp_full hs) d) ((hd.and G).mono fun z ⟨h, y', e, k, _, _, _, h1, h2⟩ => ?_)
      rw [ite_eq_right (by simp), h2]; omega
  have fin2 : ∀ d : ℤ, (∀ᶠ z in D.F, y z = sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + d) →
      D.RP (kid n s) fun z => if σ = .left then sideLen (D.Z z).x (n z) (D.tick (.first i) z) σ - 1 - y z else y z - (sideLen (D.Z z).x (n z) (D.tick (.last i) z) σ + 2) := by
    intro d hd
    cases σ
    · refine rp_congr (rp_add (rp_full hs) (1 - d)) ((hd.and G).mono fun z ⟨h, y', e, k, _, _, _, h1, h2⟩ => ?_)
      rw [ite_eq_left rfl, h2]; omega
    · refine rp_congr (rp_const hs (d - 2)) (hd.mono fun z h => ?_)
      rw [ite_eq_right (by simp)]; omega
  rcases hy with ⟨c, hc⟩ | ⟨τ, q, c, v, e, h2, h3, h4⟩
  · exfalso
    obtain ⟨z, a1, a2, a3⟩ := (hc.and (hb'.and (low_big hn.1 H.ticks.2 H.ticks.2 (.of_forall fun _ => le_rfl) σ (|c| + 1)))).exists
    rw [P965.low_self] at a3
    have := le_abs_self c; omega
  have hv : D.HP n σ (D.tick (.first i)) v := .inr ⟨τ, q, 0, v, e, h2, h3, .of_forall fun _ => (add_zero _).symm⟩
  have ca := abs_nonneg c; have cb := le_abs_self c; have cc := neg_abs_le c
  rcases hp_lt hn hL1 hv with a | a
  · obtain ⟨d, hd⟩ := hp_near hn hv hL1 (B := |c|) (by
      filter_upwards [a, h4, hb'] with z a1 a2 a3
      rw [abs_le]; constructor <;> omega)
    exact fin1 (d + c) ((hd.and h4).mono fun z h => by rw [h.2, h.1]; ring)
  rcases hp_lt hn hv (hp_add hL2 2) with b | b
  · obtain ⟨d, hd⟩ := hp_near hn hv hL2 (B := |c| + 2) (by
      filter_upwards [b, h4, hb'] with z a1 a2 a3
      rw [abs_le]; constructor <;> omega)
    exact fin2 (d + c) ((hd.and h4).mono fun z h => by rw [h.2, h.1]; ring)
  -- the place is cut off with the child
  obtain ⟨q', R⟩ : ∃ q', D.At n σ (.first i) q' v := by
    by_cases h0 : τ = .start
    · refine ⟨_, h3.stay H.ticks.1 (a.mono fun z h => ?_)⟩
      rw [← congrFun e z, min_self, max_self, P965.low_self]
      omega
    · exact ⟨_, h3.same H.ticks.1 (.of_forall fun z => (congrFun e z).symm) h0⟩
  cases σ
  · refine rp_congr (rp_add (rp_of (q := .born i q') (v := fun z => (sideLen (D.Z z).x (n z) (D.tick (.first i) z) .left : ℤ) - 1 - v z) ?_) (-c)) (h4.mono fun z h => ?_)
    · filter_upwards [R, G, a, b] with z ⟨r1, _⟩ ⟨y', e', k, g1, g2, g3, g4, _⟩ a1 b1
      rw [← g3]
      refine .born_left (H z) g1 g2 r1 ?_ ?_
      · change ((y'.frame.sideList .left).length : ℤ) - k ≤ v z; rw [g3]; omega
      · change v z ≤ ((y'.frame.sideList .left).length : ℤ); rw [g3]; omega
    · rw [ite_eq_left rfl, h]; ring
  · refine rp_congr (rp_add (rp_of (q := .born i q') (v := fun z => v z - ((sideLen (D.Z z).x (n z) (D.tick (.last i) z) .right : ℤ) + 2)) ?_) c) (h4.mono fun z h => ?_)
    · filter_upwards [R, G, a, b] with z ⟨r1, _⟩ ⟨y', e', k, g1, g2, g3, g4, _⟩ a1 b1
      have : (sideLen (D.Z z).x (n z) (D.tick (.last i) z) .right : ℤ) + 2 = y'.frame.right.length - k := by
        change _ = ((y'.frame.sideList .right).length : ℤ) - k; rw [g3]; omega
      rw [this]
      refine .born_right (H z) g1 g2 r1 ?_ ?_
      · omega
      · change v z ≤ ((y'.frame.sideList .right).length : ℤ); rw [g3]; omega
    · rw [ite_eq_right (by simp), h]; ring

theorem cal_const (hn : D.Cal n) (b : Bool) (j : ℕ) : n (b,j) = n (b,0) := by obtain ⟨i, k, r, -, -, rfl⟩ := hn; rfl

/-- Two kids are cut off at different steps, in one order. -/
theorem sib (hn : D.Rd n) (hs : D.Cal (kid n s)) (hs' : D.Cal (kid n s')) (hne : s ≠ s') :
    (∀ᶠ z in D.F, birthStep (D.Z z).x (n z) (s z) < birthStep (D.Z z).x (n z) (s' z)) ∨ ∀ᶠ z in D.F, birthStep (D.Z z).x (n z) (s' z) < birthStep (D.Z z).x (n z) (s z) := by
  obtain ⟨i, H, hb⟩ := birth hn.1 hs
  obtain ⟨i', H', hb'⟩ := birth hn.1 hs'
  rcases cut_lt hn H.cuts.1 H'.cuts.1 with h | h
  · exact .inl ((h.and (hb.and hb')).mono fun z ⟨a, b, c⟩ => by rw [← b, ← c]; exact a)
  rcases cut_lt hn H'.cuts.1 H.cuts.1 with h' | h'
  · exact .inr ((h'.and (hb.and hb')).mono fun z ⟨a, b, c⟩ => by rw [← b, ← c]; exact a)
  exfalso
  apply hne
  have sc : ∀ {s}, D.Cal (kid n s) → ∀ b j, s (b,j) = s (b,0) := fun {s} hs b j => by
    have h1 : P873.child (n (b,j)) (s (b,j)) = P873.child (n (b,0)) (s (b,0)) := cal_const hs b j
    exact (kids_inj h1).2
  have nam : ∀ {s}, D.Cal (kid n s) → ∀ b, P873.child (n (b,0)) (s (b,0)) ∈ Names (D.A b).p (D.A b).ω (D.A b).h (D.A b).m := fun {s} hs b => by
    obtain ⟨i, k, r, hr, -, e⟩ := hs
    obtain ⟨u, hu⟩ := partner false b hr
    refine .inl ?_
    rw [show P873.child (n (b,0)) (s (b,0)) = D.nm b i k from congrFun e (b,0)]
    exact base0 b hu
  funext ⟨b, j⟩
  rw [sc hs, sc hs']
  by_contra hd
  have eq : ∀ᶠ j in (D.U : Filter ℕ), birthStep (D.Z (b,j)).x (n (b,0)) (s (b,0)) = birthStep (D.Z (b,j)).x (n (b,0)) (s' (b,0)) := by
    filter_upwards [D.ev.1 h b, D.ev.1 h' b, D.ev.1 hb b, D.ev.1 hb' b] with j a1 a2 a3 a4
    rw [cal_const hn.1, sc hs] at a3; rw [cal_const hn.1, sc hs'] at a4
    rw [← a3, ← a4]; omega
  rcases (D.E b).sib (nam hs b) (nam hs' b) hd with k | k
  · obtain ⟨j, a1, a2⟩ := (eq.and (D.up k)).exists; exact a2.ne a1
  · obtain ⟨j, a1, a2⟩ := (eq.and (D.up k)).exists; exact a2.ne a1.symm

theorem roots (D : Duo) : ∀ᶠ z in D.F, Disjoint (nameDarts (D.Z z).x []) (nameDarts (D.Z z).x [0]) :=
  of_top fun b => (sit_ev (D.E b).late.typ).mono fun _ S => roots_disjoint S

theorem cut_len (hn : D.Rd n) {t : Bool × ℕ → ℕ} (ht : D.Cut n t) : ∀ᶠ z in D.F, t z ≤ (mosaicTrace (D.Z z).x (n z)).length := by
  obtain ⟨τ, rfl, h⟩ := ht
  obtain ⟨⟨i, k, r, hr, hk, rfl⟩, -⟩ := hn
  refine D.ev.2 fun b => ?_
  obtain ⟨t, h1, h2⟩ := tick_time b (side_tick h b)
  filter_upwards [D.up h2, D.up ((D.E b).late.cut (here hr hk b) h1)] with j a1 a2
  change ((D.A b).stage j).tick τ ≤ _
  rw [a1]; exact a2

/-- **The two sequences are a `Ctx`.** -/
theorem ctx (D : Duo) : Ctx D.world where
  alive _ hn := alive hn.1
  known _ hn := known hn
  caller _ hn := hn.1
  start _ hn := ⟨.start, rfl, start_tick⟩
  cut _ hn _ ht := cut_len hn ht
  order _ hn _ _ ht hu := cut_lt hn ht hu
  tops _ hn _ _ ht hu hl s := tops hn ht hu hl s
  parent _ hn := parent hn
  births _ hn _ hs := births hn hs
  sib _ hn _ _ hs hs' hne := sib hn hs hs' hne
  roots := roots D
  rp_congr H e := rp_congr H e
  rp_add H d := rp_add H d
  rp_const hn d := rp_const hn d
  rp_full hn := rp_full hn
  rp_src hn := rp_src hn
  rp_tgt hn := rp_tgt hn
  rp_lt hn H H' := rp_lt hn H H'
  hp_congr H e := hp_congr H e
  hp_add H d := hp_add H d
  hp_const _ _ d := .inl ⟨d, .of_forall fun _ => rfl⟩
  hp_low hn ht hu hl := hp_low hn ht hu hl _
  hp_lt hn _ H H' := hp_lt hn H H'
  hp_stay hn ht hu H hl := hp_stay hn ht hu H hl
  hp_left hn H hy := hp_left hn H hy
  hp_left' hn H hy := hp_left' hn H hy
  hp_right hn H hy := hp_right hn H hy
  hp_right' hn H hy := hp_right' hn H hy

end CriticalFK.P2115.Duo
