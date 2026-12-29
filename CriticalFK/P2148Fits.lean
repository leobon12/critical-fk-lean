import CriticalFK.P2148Mate

/-! P2148, part 7 (deterministic): the family of partners fits (`fits_of`). Parts which do nothing twice have partners which do nothing twice (`apart_of`): a place where two partners clash has a partner, where the two parts clash.
A gap of a ring of r' which leaves W is free outside of W; a gap in W is a gap of the ring of r (`loose_of`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2148
open K13 (Visit)
open P1832 P1855 P2082 P1548
open P598 (BornAt KidMatch SameChild SamePassage SameEnd nodeAt)
open P1996 (span)
open P2067 (Alive ringPath)

variable {W : Window} {r r' : Full} {V V' : S12.Address → Visit} {a a' b b' : S12.Address} {P P' Q Q' : Part}

/-! ### Partners exist -/

theorem rest_span {v : I01.SurfaceInput} {s t : ℝ≥0} : span v a s t ⊆ P598.rest .marks v a s :=
  closure_mono (biUnion_mono (fun _ ⟨k, τ, h1, h2, _⟩ => ⟨k, τ, h1, h2⟩) fun _ _ => subset_rfl)

theorem alive_more {v : I01.SurfaceInput} {s : ℝ≥0} (h : Alive v a s) : ∃ ℓ : ℝ≥0, 0 < ℓ ∧ Alive v a (s + ℓ) := by
  obtain ⟨p, h1, h2⟩ := h
  obtain ⟨T, t1, t2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 h2
  have t1 : s < T := by exact_mod_cast t1
  exact ⟨T - s, tsub_pos_of_lt t1, p, h1, by rwa [add_tsub_cancel_of_le t1.le]⟩

theorem arc_uses {κ d : ℝ} {e f e' f' : Cut} (hc : (κ,d) ∈ maps W r r' V V') (h : ArcMate W r r' V V' κ d b e f b' e' f') {k : ℕ} {φ' : ℝ} (he : e' = .mark k φ' ∨ f' = .mark k φ') :
    ∃ φ, (e = .mark k φ ∨ f = .mark k φ) ∧ ∃ c ∈ maps W r r' V V', φ' = c.1 * φ + c.2 := by
  obtain ⟨φ, g1, g2, -⟩ := arc_mark h he
  exact ⟨φ, g1, _, hc, g2⟩

theorem clock_map (L : Link W (tt r) (tt r') V V') {x x' : ℕ × S12.Address} {φ φ' : ℝ} (h : Corr W r r' V V' x φ x' φ') (hx : x.1 = 0) : ∃ c ∈ maps W r r' V V', φ' = c.1 * φ + c.2 := by
  cases h with
  | clock h => exact ⟨_, .inl ⟨_, h.shift L.two.uniq, rfl⟩, by ring⟩
  | ring => cases hx

/-- **Every part in W has a partner**, and its marks are moved by the countably many maps. -/
theorem mate_exists (L : Link W (tt r) (tt r') V V') (hP : Proper r.1.1 P) (hin : body r P ⊆ onSphere W) :
    ∃ P', Mate W r r' V V' P P' ∧ ∀ k x' φ', P'.Uses k x' φ' → ∃ x φ, P.Uses k x φ ∧ ∃ c ∈ maps W r r' V V', φ' = c.1 * φ + c.2 := by
  cases P with
  | sweep a e f =>
    obtain ⟨s, t, p, h1, h2, h3, h4, h5⟩ := hP
    have hin : span r.1.1 a s t ⊆ onSphere W := by rw [← sweep_bulk L.one.tree h2 h3]; exact hin
    obtain ⟨ℓ, rfl⟩ := exists_add_of_le h4.le
    have h0 : 0 < ℓ := pos_of_lt_add_right h4
    have ha : Alive r.1.1 a (s + ℓ) := ⟨p, h1, h5⟩
    obtain ⟨a', s', hS⟩ := L.pass a s (s + ℓ) p h1 h4 h5 ((P1996.trunk_span _ _ _).trans hin)
    have hM := match_of_passage hS
    obtain ⟨e', he⟩ := stop_mate h2 (fun k => by obtain ⟨_, _, _, _, _, q, _⟩ := hS; exact q.1 k) fun k => by
      have := near_in L hM ha hin h0 (zero_le) (by rwa [add_zero]); rwa [add_zero, add_zero] at this
    obtain ⟨f', hf⟩ := stop_mate (s' := s' + ℓ) h3 (fun k => absurd k (pos_of_gt h4).ne') fun k => near_in L hM ha hin h0 le_rfl k
    have hm : Mate W r r' V V' (.sweep a e f) (.sweep a' e' f') := .sweep h0 he hf hS ha hin
    refine ⟨_, hm, fun k x' φ' hu => ?_⟩
    obtain ⟨x, φ, g1, g2⟩ := hm.uses hu
    exact ⟨x, φ, g1, clock_map L g2 (by obtain ⟨_, _, rfl, _⟩ := g1; rfl)⟩
  | rest a e =>
    obtain ⟨s, p, h1, h2, h3, h4⟩ := hP
    have hin : P598.rest .marks r.1.1 a s ⊆ onSphere W := by rw [← rest_bulk L.one.tree h2]; exact hin
    obtain ⟨a', s', hS⟩ := L.ends a s p h1 h3 h4 hin
    obtain ⟨ℓ, h0, ha⟩ := alive_more ⟨p, h1, h3⟩
    obtain ⟨e', he⟩ := stop_mate h2 (fun k => by obtain ⟨_, _, _, _, _, q, _⟩ := hS; exact q.1 k) fun k => by
      have := near_in L (match_of_end hS ha) ha (rest_span.trans hin) h0 (zero_le) (by rwa [add_zero]); rwa [add_zero, add_zero] at this
    have hm : Mate W r r' V V' (.rest a e) (.rest a' e') := .rest he hS ⟨p, h1, h3⟩ hin
    refine ⟨_, hm, fun k x' φ' hu => ?_⟩
    obtain ⟨x, φ, g1, g2⟩ := hm.uses hu
    exact ⟨x, φ, g1, clock_map L g2 (by obtain ⟨_, _, rfl, _⟩ := g1; rfl)⟩
  | bridge a i =>
    obtain ⟨k, τ, c, h1, h2, h3⟩ := hP
    have hal := born_alive h1
    rw [bridge_body L.one.tree h1, turn_point L.one hal.1 hal.2] at hin
    obtain ⟨a', τ', hN⟩ := near_of_mem L hal.1 hal.2 (hin rfl)
    obtain ⟨i', g1, g2⟩ := hN.born h1
    obtain ⟨c', c1, c2⟩ := kid_positive L.one.good (P598.kid a i)
    cases Option.some.inj (h2.symm.trans c1)
    exact ⟨_, .bridge hN h1 g1 g2 (c2.symm.trans h3) ((kid_signs L g2).1.symm.trans (c2.symm.trans h3)), fun _ _ _ hu => hu.elim⟩
  | slice a i e f =>
    obtain ⟨⟨k, τ, c, h1, h2, h3⟩, h4⟩ := hP
    obtain ⟨c', c1, c2⟩ := kid_positive L.one.good (P598.kid a i)
    cases Option.some.inj (h2.symm.trans c1)
    obtain ⟨b', κ, d, e', f', hc, hA⟩ := arc_mate L (c2.symm.trans h3) (kid_ne a i).2 h4 (by rw [← arc_eq L.one.good]; exact hin)
    obtain ⟨a', i', rfl⟩ : ∃ a' i', b' = P598.kid a' i' := by
      rcases P1311.address_cases b' with rfl | rfl | ⟨a', i', rfl⟩
      · exact absurd (hA.ring.nil.2 rfl) (kid_ne a i).1
      · exact absurd (hA.ring.red.2 rfl) (kid_ne a i).2
      · exact ⟨a', i', (P1860.kid_child a' i').symm⟩
    refine ⟨_, .slice κ d hA, fun k x' φ' hu => ?_⟩
    obtain ⟨he, rfl⟩ := hu
    obtain ⟨φ, g1, g2⟩ := arc_uses hc hA he
    exact ⟨_, φ, ⟨g1, rfl⟩, g2⟩
  | central e f =>
    obtain ⟨b', κ, d, e', f', hc, hA⟩ := arc_mate L L.one.good.tour.tour.blue.positive (by simp) hP (by rw [← arc_eq L.one.good]; exact hin)
    obtain rfl := hA.ring.nil.1 rfl
    refine ⟨_, .central κ d hA, fun k x' φ' hu => ?_⟩
    obtain ⟨he, rfl⟩ := hu
    obtain ⟨φ, g1, g2⟩ := arc_uses hc hA he
    exact ⟨_, φ, ⟨g1, rfl⟩, g2⟩

/-! ### Work and births -/

theorem works_home {v : I01.SurfaceInput} {τ : ℝ≥0} (h : WorksAt v P a τ) : P.home = some a := by
  cases P with
  | sweep => rw [h.1]; rfl
  | rest => rw [h.1]; rfl
  | bridge => exact h.elim
  | slice => exact h.elim
  | central => exact h.elim

/-- **Work at a place**, and at its partner. -/
theorem Mate.works (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') {τ : ℝ≥0} (hw : WorksAt r.1.1 P a τ) (ha : Alive r.1.1 a τ) : ∃ a' τ', WorksAt r'.1.1 P' a' τ' ∧ Near W r.1.1 r'.1.1 a τ a' τ' := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    obtain ⟨rfl, s₁, t₁, g1, g2, g3, g4⟩ := hw
    obtain rfl := at_only L.one.tree h1.at g1
    obtain rfl := at_only L.one.tree h2.at g2
    obtain ⟨u, rfl⟩ := exists_add_of_le g3.le
    have hu : u < _ := (add_lt_add_iff_left _).1 g4
    have h0' : 0 < u := pos_of_lt_add_right g3
    exact ⟨_, _, ⟨rfl, _, _, h1.symm.at, h2.symm.at, lt_add_of_pos_right _ h0', add_lt_add_right hu _⟩, near_in L (match_of_passage h3) h4 h5 h0 hu.le (pos_of_gt g3)⟩
  | rest h1 h2 h3 h4 =>
    obtain ⟨rfl, s₁, g1, g3⟩ := hw
    obtain rfl := at_only L.one.tree h1.at g1
    obtain ⟨u, rfl⟩ := exists_add_of_le g3.le
    have h0' : 0 < u := pos_of_lt_add_right g3
    exact ⟨_, _, ⟨rfl, _, h1.symm.at, lt_add_of_pos_right _ h0'⟩, near_in L (match_of_end h2 ha) ha (rest_span.trans h4) h0' le_rfl (pos_of_gt g3)⟩
  | bridge => exact hw.elim
  | slice => exact hw.elim
  | central => exact hw.elim

/-- A part which works after the end of its caller is a rest, and works from some time on. -/
theorem works_late (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') {τ : ℝ≥0} (hw : WorksAt r.1.1 P a τ) (hd : ¬ Alive r.1.1 a τ) : ∃ s, Alive r.1.1 a s ∧ ∀ t, s < t → WorksAt r.1.1 P a t := by
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    obtain ⟨rfl, s₁, t₁, g1, g2, g3, g4⟩ := hw
    obtain rfl := at_only L.one.tree h2.at g2
    exact absurd (alive_mono h4 g4.le) hd
  | rest h1 h2 h3 h4 =>
    obtain ⟨rfl, -⟩ := hw
    exact ⟨_, h3, fun t ht => ⟨rfl, _, h1.at, ht⟩⟩
  | bridge => exact hw.elim
  | slice => exact hw.elim
  | central => exact hw.elim

/-- A place where a sweep or a rest works. -/
theorem Mate.spot (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') (hh : P.home = some a) (hb : (bulk r.1.1 P).Nonempty) : ∃ a' τ τ', P'.home = some a' ∧ Near W r.1.1 r'.1.1 a τ a' τ' := by
  obtain ⟨τ, hw, ha⟩ : ∃ τ, WorksAt r.1.1 P a τ ∧ Alive r.1.1 a τ := by
    cases h with
    | sweep h0 h1 h2 h3 h4 h5 =>
      cases Option.some.inj hh
      obtain ⟨u, u1, u2⟩ := exists_between h0
      exact ⟨_, ⟨rfl, _, _, h1.at, h2.at, lt_add_of_pos_right _ u1, add_lt_add_right u2 _⟩, alive_mono h4 (add_le_add_right u2.le _)⟩
    | rest h1 h2 h3 h4 =>
      cases Option.some.inj hh
      obtain ⟨ℓ, l1, l2⟩ := alive_more h3
      exact ⟨_, ⟨rfl, _, h1.at, lt_add_of_pos_right _ l1⟩, l2⟩
    | bridge => exact absurd hb not_nonempty_empty
    | slice => exact absurd hb not_nonempty_empty
    | central => exact absurd hb not_nonempty_empty
  obtain ⟨a', τ', g1, g2⟩ := h.works L hw ha
  exact ⟨a', τ, τ', works_home g1, g2⟩

theorem below_iff {d c : S12.Address} (hd : d ≠ []) : c = P598.below' d b ↔ c = d ++ b := by unfold P598.below'; rw [ite_eq_right hd]

/-- **Parts behind a birth.** -/
theorem Mate.home_under (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') {τ τ' : ℝ≥0} {i i' : ℕ} (hN : Near W r.1.1 r'.1.1 a τ a' τ')
    (hK : KidMatch .marks (points W) r.1.1 (P598.kid a i) r'.1.1 (P598.kid a' i')) (hh : P.home = some b) (hp : P598.kid a i <+: b) : ∃ b', P'.home = some b' ∧ P598.kid a' i' <+: b' := by
  have hu : ∀ {b' : S12.Address} {σ σ' : ℝ≥0}, Near W r.1.1 r'.1.1 b σ b' σ' → P598.kid a' i' <+: b' := fun hM => under_near L hM (kid_ne a i).1 (kid_ne a' i').1 hK.2.2.1 hp
  cases h with
  | sweep h0 h1 h2 h3 h4 h5 =>
    cases Option.some.inj hh
    exact ⟨_, rfl, hu (near_in L (match_of_passage h3) h4 h5 h0 le_rfl (add_pos_of_nonneg_of_pos (zero_le) h0))⟩
  | rest h1 h2 h3 h4 =>
    cases Option.some.inj hh
    obtain ⟨ℓ, l1, l2⟩ := alive_more h3
    exact ⟨_, rfl, hu (near_in L (match_of_end h2 l2) l2 (rest_span.trans h4) l1 le_rfl (add_pos_of_nonneg_of_pos (zero_le) l1))⟩
  | bridge h1 h2 h3 h4 h5 h6 => cases Option.some.inj hh; exact ⟨_, rfl, hu h1⟩
  | @slice a₁ a₁' j j' e f e' f' κ d h =>
    obtain rfl : a₁ = b := Option.some.inj hh
    have hb : a₁ ≠ [] := fun k => (kid_ne a i).1 (List.prefix_nil.1 (k ▸ hp))
    have h1 : P598.kid a i <+: P598.kid a₁ j := hp.trans (prefix_up hb List.prefix_rfl)
    obtain ⟨g1, g2⟩ := under_ring L h.ring hN hK h1 fun k => by
      obtain ⟨rfl, -⟩ := kid_two k; exact kid_long hp List.prefix_rfl
    exact ⟨_, rfl, (prefix_kid (kid_ne a' i').1 g1).resolve_left g2⟩
  | central => cases hh

/-- **What happens at a place happens at its partner.** -/
theorem Mate.happens (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') {τ τ' : ℝ≥0} (hN : Near W r.1.1 r'.1.1 a τ a' τ') (hh : Happens r.1.1 P a τ) : Happens r'.1.1 P' a' τ' := by
  rcases hh with hw | ⟨i, k, hb, hp⟩ | ⟨i, k, b, c, hb, hh, hc⟩
  · obtain ⟨b', σ', g1, g2⟩ := h.works L hw hN.alive.1
    obtain ⟨rfl, rfl⟩ := hN.only L.two.uniq g2
    exact .inl g1
  · obtain ⟨i', hb', hK⟩ := hN.born hb
    refine .inr (.inl ⟨i', k, hb', ?_⟩)
    rcases hp with rfl | ⟨e, f, rfl⟩
    · cases h with
      | bridge h1 h2 h3 h4 h5 h6 =>
        obtain rfl := L.one.tree.once _ _ _ _ _ _ hb h2
        obtain ⟨rfl, rfl⟩ := hN.only L.two.uniq h1
        obtain rfl := L.two.tree.apart _ _ _ _ _ _ hb' h3
        exact .inl rfl
    · cases h with
      | slice κ d h =>
        obtain ⟨rfl, rfl⟩ := kid_two (h.ring.only L (kid_ring L hK h.ring.pos h.ring.meet))
        exact .inr ⟨_, _, rfl⟩
  · obtain ⟨i', hb', hK⟩ := hN.born hb
    have hc := (below_iff (show P598.kid a i ≠ [] from (kid_ne a i).1)).1 hc
    obtain ⟨b', g1, c', g2⟩ := h.home_under L hN hK hh ⟨c, hc.symm⟩
    exact .inr (.inr ⟨i', k, b', c', hb', g1, (below_iff (kid_ne a' i').1).2 g2.symm⟩)

/-! ### Nothing is done twice -/

theorem clash (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') (h₁ : Mate W r r' V V' Q Q') (hA : ∀ a τ, WorksAt r.1.1 P a τ → ¬ Happens r.1.1 Q a τ) :
    ∀ a τ, WorksAt r'.1.1 P' a τ → ¬ Happens r'.1.1 Q' a τ := by
  have live : ∀ a τ, Alive r'.1.1 a τ → WorksAt r'.1.1 P' a τ → ¬ Happens r'.1.1 Q' a τ := fun a τ ha hw hh => by
    obtain ⟨b, σ, g1, g2⟩ := (h.symm L).works L.symm hw ha
    exact hA b σ g1 ((h₁.symm L).happens L.symm g2 hh)
  intro a τ hw hh
  by_cases ha : Alive r'.1.1 a τ
  · exact live a τ ha hw hh
  rcases hh with hq | ⟨i, k, hb, -⟩ | ⟨i, k, b, c, hb, -⟩
  · obtain ⟨s, s1, s2⟩ := works_late L.symm (h.symm L) hw ha
    obtain ⟨t, t1, t2⟩ := works_late L.symm (h₁.symm L) hq ha
    obtain ⟨m, m1, m2, m3⟩ : ∃ m, Alive r'.1.1 a m ∧ s ≤ m ∧ t ≤ m := by
      rcases le_total s t with k | k
      · exact ⟨t, t1, k, le_rfl⟩
      · exact ⟨s, s1, le_rfl, k⟩
    obtain ⟨ℓ, l1, l2⟩ := alive_more m1
    have lt := lt_add_of_pos_right m l1
    exact live a _ l2 (s2 _ (m2.trans_lt lt)) (.inl (t2 _ (m3.trans_lt lt)))
  · exact ha (born_alive hb).2
  · exact ha (born_alive hb).2

/-- The arc of a partner. -/
theorem Mate.arcOf (h : Mate W r r' V V' P P') {e' f' : Cut} (ho : ArcOf P' b' e' f') : ∃ b e f κ d, ArcOf P b e f ∧ ArcMate W r r' V V' κ d b e f b' e' f' := by
  cases h with
  | slice κ d h =>
    rcases ho with ⟨a, i, g, rfl⟩ | ⟨g, -⟩
    · cases g; exact ⟨_, _, _, κ, d, .inl ⟨_, _, rfl, rfl⟩, h⟩
    · cases g
  | central κ d h =>
    rcases ho with ⟨a, i, g, -⟩ | ⟨g, rfl⟩
    · cases g
    · cases g; exact ⟨_, _, _, κ, d, .inr ⟨rfl, rfl⟩, h⟩
  | sweep => rcases ho with ⟨_, _, g, -⟩ | ⟨g, -⟩ <;> cases g
  | rest => rcases ho with ⟨_, _, g, -⟩ | ⟨g, -⟩ <;> cases g
  | bridge => rcases ho with ⟨_, _, g, -⟩ | ⟨g, -⟩ <;> cases g

theorem ArcMate.pull (L : Link W (tt r) (tt r') V V') {κ d : ℝ} {e f e' f' : Cut} (h : ArcMate W r r' V V' κ d b e f b' e' f') {T' : ℝ} (hT : T' ∈ Ioo e'.pos f'.pos) :
    ∃ T ∈ Ioo e.pos f.pos, ringPath r.1.1 r.2 V b T = ringPath r'.1.1 r'.2 V' b' T' := by
  have g := h.symm L
  refine ⟨κ⁻¹ * T' + -(κ⁻¹ * d), ⟨?_, ?_⟩, g.path T' (Ioo_subset_Icc_self hT)⟩
  · rw [g.begins]; linarith [mul_lt_mul_of_pos_left hT.1 g.pos]
  · rw [g.ends]; linarith [mul_lt_mul_of_pos_left hT.2 g.pos]

/-- **Arcs which are apart have partners which are apart.** -/
theorem arcs_apart (L : Link W (tt r) (tt r') V V') {κ d κ₁ d₁ : ℝ} {e f e' f' e₁ f₁ e₁' f₁' : Cut} (h : ArcMate W r r' V V' κ d b e f b' e' f') (h₁ : ArcMate W r r' V V' κ₁ d₁ b e₁ f₁ b' e₁' f₁')
    (hA : f.pos ≤ e₁.pos ∨ f₁.pos ≤ e.pos) : f'.pos ≤ e₁'.pos ∨ f₁'.pos ≤ e'.pos := by
  by_contra hn
  push Not at hn
  obtain ⟨T', t1, t2⟩ := exists_between (max_lt (lt_min h.ok'.2.2 hn.2) (lt_min hn.1 h₁.ok'.2.2))
  obtain ⟨T, q1, q2⟩ := h.pull L ⟨(le_max_left _ _).trans_lt t1, t2.trans_le (min_le_left _ _)⟩
  obtain ⟨T₁, p1, p2⟩ := h₁.pull L ⟨(le_max_right _ _).trans_lt t1, t2.trans_le (min_le_right _ _)⟩
  have m := cut_mem h.ok.1
  have m' := cut_mem h.ok.2.1
  have n := cut_mem h₁.ok.1
  have n' := cut_mem h₁.ok.2.1
  have := ring_once L.one.good h.ring.pos T ⟨m.1.trans_lt q1.1, q1.2.trans_le m'.2⟩ T₁ ⟨n.1.trans p1.1.le, p1.2.le.trans n'.2⟩ (q2.trans p2.symm)
  rcases hA with k | k <;> linarith [q1.1, q1.2, p1.1, p1.2]

theorem apart_of (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') (h₁ : Mate W r r' V V' Q Q') (hA : Apart r.1.1 P Q) : Apart r'.1.1 P' Q' := by
  obtain ⟨A1, A2, A3, A4⟩ := hA
  refine ⟨clash L h h₁ A1, clash L h₁ h A2, ?_, ?_⟩
  · rintro a i rfl rfl
    cases h with
    | bridge h1 h2 h3 =>
      cases h₁ with
      | bridge g1 g2 g3 =>
        obtain rfl := L.two.tree.once _ _ _ _ _ _ h3 g3
        obtain ⟨rfl, rfl⟩ := h1.symm.only L.one.uniq g1.symm
        obtain rfl := L.one.tree.apart _ _ _ _ _ _ h2 g2
        exact A3 _ _ rfl rfl
  · intro c e' f' e₁' f₁' o o₁
    obtain ⟨b, e, f, κ, d, g1, g2⟩ := h.arcOf o
    obtain ⟨b₁, e₁, f₁, κ₁, d₁, p1, p2⟩ := h₁.arcOf o₁
    obtain rfl := g2.ring.only' L p2.ring
    exact arcs_apart L g2 p2 (A4 _ _ _ _ _ g1 p1)

/-! ### Gaps -/

theorem Mate.behind (L : Link W (tt r) (tt r') V V') (h : Mate W r r' V V' P P') (hb : (bulk r.1.1 P).Nonempty) (hR : Ring W (tt r) (tt r') V V' b b') (hh : ∃ d, P.home = some d ∧ Behind b d) : ∃ d, P'.home = some d ∧ Behind b' d := by
  obtain ⟨d, h1, h2⟩ := hh
  obtain ⟨d', τ, τ', g1, g2⟩ := h.spot L h1 hb
  refine ⟨d', g1, ?_⟩
  unfold Behind at h2 ⊢
  by_cases k : b = []
  · subst k
    obtain rfl := hR.nil.1 rfl
    rw [ite_eq_left rfl] at h2 ⊢
    obtain ⟨c, rfl⟩ := h2
    obtain ⟨c', rfl⟩ := under_near L g2 (d := [0]) (d' := [0]) (by simp) (by simp) (hR.other L) ⟨c, rfl⟩
    exact ⟨c', rfl⟩
  · have k' := mt hR.nil.2 k
    rw [ite_eq_right k] at h2
    rw [ite_eq_right k']
    obtain ⟨c, rfl⟩ := h2
    obtain ⟨c', rfl⟩ := under_near L g2 k k' hR.core ⟨c, rfl⟩
    exact ⟨c', rfl⟩

theorem cut_at {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) : ∃ e : Cut, e.Inner ∧ e.pos = φ := by
  rcases h0.lt_or_eq with k | rfl
  · rcases h1.lt_or_eq with k' | rfl
    · exact ⟨.mark 0 φ, ⟨k, k'⟩, rfl⟩
    · exact ⟨.stop, trivial, rfl⟩
  · exact ⟨.start, trivial, rfl⟩

theorem cut_ends {e e' : Cut} (h : SameCut e e') (h1 : e.Inner) (h2 : e'.Inner) : (e.pos = 0 ↔ e'.pos = 0) ∧ (e.pos = 1 ↔ e'.pos = 1) := by
  cases e <;> cases e' <;> first | exact ⟨Iff.rfl, Iff.rfl⟩ | exact h.elim | exact ⟨iff_of_false h1.1.ne' h2.1.ne', iff_of_false h1.2.ne h2.2.ne⟩

/-- **The gaps of the partners**; π and π' are partners, part by part. -/
theorem loose_of (L : Link W (tt r) (tt r') V V') {π π' : List Part} (hF : Fits r π) (h1 : ∀ P ∈ π, ∃ P' ∈ π', Mate W r r' V V' P P') (h2 : ∀ P' ∈ π', ∃ P ∈ π, Mate W r r' V V' P P')
    (b' : S12.Address) (hb : b' = [] ∨ P1823.SignAt r'.1.1.1 b' ∧ b' ≠ [0]) (φ' ψ' : ℝ) (h0 : 0 ≤ φ') (hlt : φ' < ψ') (hl : ψ' ≤ 1) (hs : φ' = 0 ∨ ∃ P ∈ π', ∃ e f, ArcOf P b' e f ∧ f.pos = φ')
    (ht : ψ' = 1 ∨ ∃ P ∈ π', ∃ e f, ArcOf P b' e f ∧ e.pos = ψ') (hg : ∀ P ∈ π', ∀ e f, ArcOf P b' e f → ψ' ≤ e.pos ∨ f.pos ≤ φ') :
    ∃ y ∈ arc r' b' φ' ψ', ∀ P ∈ π', (∃ d, P.home = some d ∧ Behind b' d) → y ∉ bulk r'.1.1 P := by
  by_cases hin : arc r' b' φ' ψ' ⊆ onSphere W
  swap
  · obtain ⟨y, y1, y2⟩ := not_subset.1 hin
    refine ⟨y, y1, fun P' hP _ hy => ?_⟩
    obtain ⟨P, -, hM⟩ := h2 P' hP
    exact y2 ((hM.symm L).bulk_in L.symm hy)
  have pos_iff : ∀ {r : Full} {V : S12.Address → Visit}, Good (tt r) V → ∀ b, P1823.SignAt r.1.1.1 b ↔ (V b).positive = true := fun {r V} g b => by
    obtain ⟨c, c1, c2⟩ := kid_positive g b
    have c3 := P2036.nodeAt_inr c1
    unfold P1823.SignAt
    rw [← c2, show r.1.1.1 b = .inr c from c3]
    exact Iff.rfl
  have hp : (V' b').positive = true := by
    rcases hb with rfl | hb
    · exact L.two.good.tour.tour.blue.positive
    · exact (pos_iff L.two.good b').1 hb.1
  have hr : b' ≠ [0] := by rcases hb with rfl | hb; exacts [by simp, hb.2]
  obtain ⟨e₀, i1, rfl⟩ := cut_at h0 (hlt.le.trans hl)
  obtain ⟨f₀, i2, rfl⟩ := cut_at (h0.trans hlt.le) hl
  obtain ⟨b, κ, d, e, f, -, hA⟩ := arc_mate L.symm hp hr ⟨i1, i2, hlt⟩ (by rw [← arc_eq L.two.good]; exact hin)
  have hA' := hA.symm L.symm
  have o := hA.ok'
  have me := cut_mem o.1
  have mf := cut_mem o.2.1
  have ce := cut_ends hA.first i1 o.1
  have cf := cut_ends hA.last i2 o.2.1
  -- the gap of r
  obtain ⟨y, y1, y2⟩ := hF.loose b (by
      by_cases k : b = []
      · exact .inl k
      · exact .inr ⟨(pos_iff L.one.good b).2 hA.ring.pos', mt hA.ring.red.2 hr⟩) e.pos f.pos me.1 o.2.2 mf.2 (by
      by_cases k : e.pos = 0
      · exact .inl k
      obtain ⟨P', hP, e₁', f₁', q1, q2⟩ := hs.resolve_left (mt ce.1.1 k)
      obtain ⟨P, hP, hM⟩ := h2 P' hP
      obtain ⟨b₁, e₁, f₁, κ₁, d₁, p1, p2⟩ := hM.arcOf q1
      obtain rfl := p2.ring.only' L (hA.ring.symm L.symm)
      refine .inr ⟨P, hP, e₁, f₁, p1, ?_⟩
      have x1 := p2.path _ (right_mem_Icc.2 p2.ok.2.2.le)
      have x2 := hA'.path _ (left_mem_Icc.2 o.2.2.le)
      rw [← p2.ends, q2] at x1
      rw [← hA'.begins] at x2
      exact (ring_once L.one.good p2.ring.pos _ ⟨me.1.lt_of_ne (Ne.symm k), o.2.2.trans_le mf.2⟩ _ (cut_mem p2.ok.2.1) (x2.symm.trans x1)).symm) (by
      by_cases k : f.pos = 1
      · exact .inl k
      obtain ⟨P', hP, e₁', f₁', q1, q2⟩ := ht.resolve_left (mt cf.2.1 k)
      obtain ⟨P, hP, hM⟩ := h2 P' hP
      obtain ⟨b₁, e₁, f₁, κ₁, d₁, p1, p2⟩ := hM.arcOf q1
      obtain rfl := p2.ring.only' L (hA.ring.symm L.symm)
      refine .inr ⟨P, hP, e₁, f₁, p1, ?_⟩
      have x1 := p2.path _ (left_mem_Icc.2 p2.ok.2.2.le)
      have x2 := hA'.path _ (right_mem_Icc.2 o.2.2.le)
      rw [← p2.begins, q2] at x1
      rw [← hA'.ends] at x2
      exact (ring_once L.one.good p2.ring.pos _ ⟨me.1.trans_lt o.2.2, mf.2.lt_of_ne k⟩ _ (cut_mem p2.ok.1) (x2.symm.trans x1)).symm) fun P hP e₁ f₁ p1 => by
      obtain ⟨P', hP', hM⟩ := h1 P hP
      obtain ⟨b₁, e₁', f₁', κ₁, d₁, q1, q2⟩ := (hM.symm L).arcOf p1
      obtain rfl := q2.ring.only' L.symm hA.ring
      exact arcs_apart L.symm hA q2 (hg P' hP' _ _ q1)
  refine ⟨y, ?_, fun P' hP hh hy => ?_⟩
  · rw [arc_eq L.two.good]
    rw [arc_eq L.one.good, hA.begins, hA.ends, hA.image le_rfl le_rfl] at y1
    exact y1
  · obtain ⟨P, hP, hM⟩ := h2 P' hP
    exact y2 P hP ((hM.symm L).behind L.symm ⟨y, hy⟩ hA.ring hh) (hM.bulk_eq L ▸ hy)

/-- **The partners fit.** -/
theorem fits_of (L : Link W (tt r) (tt r') V V') {π : List Part} (hF : Fits r π) {g : Part → Part} (hg : ∀ P ∈ π, Mate W r r' V V' P (g P)) : Fits r' (π.map g) := by
  have back : ∀ P' ∈ π.map g, ∃ P ∈ π, Mate W r r' V V' P P' := fun P' h => by
    obtain ⟨P, h1, rfl⟩ := List.mem_map.1 h; exact ⟨P, h1, hg P h1⟩
  refine ⟨fun P' h => ?_, ?_, fun P' hP Q' hQ k x φ k' x' φ' h1 h2 => ?_, ?_, loose_of L hF (fun P h => ⟨g P, List.mem_map_of_mem h, hg P h⟩) back⟩
  · obtain ⟨P, -, h1⟩ := back P' h; exact h1.proper L
  · rw [List.pairwise_map]
    exact hF.apart.imp_of_mem fun h1 h2 h => apart_of L (hg _ h1) (hg _ h2) h
  · obtain ⟨P, p1, p2⟩ := back P' hP
    obtain ⟨Q, q1, q2⟩ := back Q' hQ
    obtain ⟨y, ψ, g1, g2⟩ := p2.uses h1
    obtain ⟨y', ψ', f1, f2⟩ := q2.uses h2
    exact (hF.marks P p1 Q q1 _ _ _ _ _ _ g1 f1).trans (g2.iff L f2)
  · obtain ⟨O, o1, o2, o3⟩ := hF.room
    refine ⟨O, o1, o2, fun P' h => ?_⟩
    obtain ⟨P, h1, h2⟩ := back P' h
    rw [h2.bulk_eq L]; exact o3 P h1

/-- **One pair of tours.** -/
theorem twins_fit (L : Link W (tt r) (tt r') V V') {π : List Part} (hF : Fits r π) (hin : ∀ P ∈ π, body r P ⊆ onSphere W) :
    ∃ π', Fits r' π' ∧ List.Forall₂ (SamePart (points W) r r') π π' ∧ ∀ P' ∈ π', ∀ k x' φ', P'.Uses k x' φ' → ∃ P ∈ π, ∃ x φ, P.Uses k x φ ∧ ∃ c ∈ maps W r r' V V', φ' = c.1 * φ + c.2 := by
  choose! g g1 g2 using fun P (h : P ∈ π) => mate_exists L (hF.proper P h) (hin P h)
  refine ⟨π.map g, fits_of L hF g1, ?_, fun P' h k x' φ' hu => ?_⟩
  · rw [List.forall₂_map_right_iff, List.forall₂_same]
    exact fun P h => (g1 P h).same L
  · obtain ⟨P, h1, rfl⟩ := List.mem_map.1 h
    exact ⟨P, h1, g2 P h1 k x' φ' hu⟩

end CriticalFK.P2148
