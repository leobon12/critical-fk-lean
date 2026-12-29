import CriticalFK.P2204Near
import CriticalFK.P1886
import CriticalFK.P1338Main
import CriticalFK.P2181Slots

/-! P2204, part 11, a good sample: from some size on the common slots of a source and a consumer satisfy the three facts (`facts_ev`): shifts are equal or far apart; two common slots which are close in the source have one value, or the branch of the
later one goes on; between two common slots of one value all slots of the source are common and have this value. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2204
open I01 S08 S03 P799 P965 P1374 P1645 P1647 P1338 P1649 P873 P1886
open P865 (Occurs Chains firstAt firstAt_eq adm_of)
open P866 (Steady reqs pairValue sgn)
open P1801 (Comm Ports adr mem_comm Plain)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {a0 n : S12.Address} {l : List S12.Address} {c : FiniteChartCode} {s t : BoundaryPort} {Z A : Prop}

/-- The three facts at one size, with the value of the natural direction. -/
structure Facts (c : FiniteChartCode) (s t : BoundaryPort) (M : ℕ) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  far : ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, |pairValue (P1684.nat s.2.2 t.2.2) y - pairValue (P1684.nat s.2.2 t.2.2) w| ≤ M → pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w
  near : ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, y.1.2 < w.1.2 → w.1.2 ≤ y.1.2 + M → pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w ∨
    ∃ z ∈ Comm c s t x P m, w.1.2 < z.1.2 ∧ pairValue (P1684.nat s.2.2 t.2.2) z = pairValue (P1684.nat s.2.2 t.2.2) w
  fill : ∀ y ∈ Comm c s t x P m, ∀ w ∈ Comm c s t x P m, pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w → ∀ v e, (v, e) ∈ Src c s x P m → y.1.2 < e → e < w.1.2 →
    ∃ b, ((v, e), (v, b)) ∈ Comm c s t x P m ∧ pairValue (P1684.nat s.2.2 t.2.2) ((v, e), (v, b)) = pairValue (P1684.nat s.2.2 t.2.2) y

theorem sp_tall {x y : Sq} (h : Sp x y) (N : ℤ) : ∀ᶠ j in atTop, x j ≤ y j ∨ y j + N ≤ x j := by
  rcases h.cases with h | h | h
  · exact h.mono fun j hj => .inl hj.le
  · exact (h N).mono fun j hj => .inr hj
  · exact (h 0).mono fun j hj => .inl (by simpa using hj)

theorem start_tall (G : Good p ω c.key.requests m) (M : ℕ) (hn : Here p ω n) : ∀ᶠ j in atTop, ∀ σ, (M : ℤ) ≤ sideLen (p.finite j ω) n 0 σ := by
  filter_upwards [cut_top G M hn .start .left, cut_top G M hn .start .right] with j h1 h2 σ
  rw [P1680.start_side] at h1 h2
  cases σ; exacts [h1, h2]

/-- The consumer is tall. -/
theorem tall_ev (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (M : ℕ) (hn : Here p ω (adr c t)) (hocc : Occurs (reqs c) (adr c t)) {r}
    (hr : (reqs c)[t.1]? = some r) (hm : P866.moves r = true) :
    ∀ᶠ j in atTop, Tall (p.finite j ω) (adr c t) (firstAt (p.finite j ω) (p.scale j) m (reqs c) t.1) M ∧ Jumps c t (p.finite j ω) (p.scale j) m M := by
  have ha : r.address = adr c t := by unfold adr; rw [hr]; rfl
  obtain ⟨τ, h1, h2⟩ := cut_of_consumer hr hm
  rw [ha] at h1 h2
  have T : ∀ᶠ j in atTop, Tall (p.finite j ω) (adr c t) (firstAt (p.finite j ω) (p.scale j) m (reqs c) t.1) M := by
    filter_upwards [hR, trace_pos G.env (P1514.named_of_occurs hocc), start_tall G (M + 1) hn, cut_top G (M + 1) hn h1 .left, cut_top G (M + 1) hn h1 .right,
      sp_tall (G.lows_sp hn .start .start h1 h1 .left) (M + 1), sp_tall (G.lows_sp hn .start .start h1 h1 .right) (M + 1)] with j hx b1 b2 b3 b4 b5 b6
    rw [P1680.start_side] at b5 b6
    unfold lowAt at b3 b4 b5 b6
    rw [low_self, h2 _ _ hx] at b3 b4 b5 b6
    exact ⟨⟨b1.imp fun _ h => h.1, b1.choose_spec.2⟩, fun σ => by simpa using b2 σ, fun σ => by cases σ; exacts [by simpa using b3, by simpa using b4], fun σ => by cases σ; exacts [by simpa [add_assoc] using b5, by simpa [add_assoc] using b6]⟩
  have J : ∀ᶠ j in atTop, Jumps c t (p.finite j ω) (p.scale j) m M := by
    by_cases hb : ∃ a ε, (reqs c)[t.1]? = some (.bridge a ε)
    swap
    · exact .of_forall fun j h => (hb h).elim
    have hj : r.isJump = true := by obtain ⟨a, ε, h⟩ := hb; cases hr.symm.trans h; rfl
    have k1 : IsCut c.key.requests (adr c t) (.beforeJump t.1) := .before hr ha hj
    have k2 : IsCut c.key.requests (adr c t) (.afterJump t.1) := .after hr ha hj
    filter_upwards [hR, sp_tall (G.lows_sp hn k1 k1 k2 k2 .left) (M + 2), sp_tall (G.lows_sp hn k1 k1 k2 k2 .right) (M + 2)] with j hx b1 b2 _
    obtain ⟨e1, e2⟩ := step_before hx hr hj
    rw [ha] at e1 e2
    unfold lowAt at b1 b2
    rw [low_self, low_self, e1, e2] at b1 b2
    dsimp only at b1 b2
    intro σ
    cases σ <;> omega
  exact T.and J

theorem comm_of {x : PalmSample} {P : ℝ} {v e b : ℕ} (h1 : (v, e) ∈ Src c s x P m) (h2 : (v, b) ∈ chartInterface x P c.key.requests m t) : ((v, e), (v, b)) ∈ Comm c s t x P m := mem_comm.2 ⟨h1, h2, rfl⟩

/-- A terminal at the start which reads two common slots reads many. -/
theorem many_ev (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hP : Plain c) (hp : Ports s t) (M : ℕ) {rs a} (hs : (reqs c)[s.1]? = some rs)
    (hr : (reqs c)[t.1]? = some (.terminal a .start)) : ∀ᶠ j in atTop, ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, ∀ w ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.1.2 < w.1.2 →
      ∃ z ∈ Comm c s t (p.finite j ω) (p.scale j) m, M < z.1.2 := by
  have e0 : s = (s.1, true, s.2.2) := by rw [← hp.source]
  have e1 : t = (t.1, false, t.2.2) := by rw [← hp.consumer]
  rcases port_fat G hs hr s.2.2 t.2.2 with h | h | h
  · filter_upwards [h] with j h y hy
    obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
    rw [← e0, ← e1] at h
    exact (h y.1.1 y.1.2 y.2.2 h1 (by rw [← h3]; exact h2)).elim
  · filter_upwards [h, hR] with j h hx y hy w hw hlt
    rw [← e0, ← e1] at h
    have key : ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.2.2 = 0 := fun y hy => by
      obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
      rcases h y.1.1 y.1.2 y.2.2 h1 (by rw [← h3]; exact h2) with h | ⟨_, _, h, h', _⟩
      · exact h
      · cases h; exact (h' rfl).elim
    have hsort := P2181.eaten_sorted (x := p.finite j ω) (P := p.scale j) (m := m) hr rfl t.2.2
    rw [← e1] at hsort
    obtain ⟨h1, h2, h3⟩ := mem_comm.1 hy
    obtain ⟨k1, k2, k3⟩ := mem_comm.1 hw
    have hyw : y.2 = w.2 := P2181.same_place hsort h2 k2 (by rw [key y hy, key w hw])
    obtain ⟨p1, p2, p3, -⟩ := hP s t hp _ _ _ hx
    have := P1801.once p2 h1 k1 (by rw [← h3, ← k3, hyw])
    rw [this] at hlt
    omega
  · filter_upwards [h (M + 2), hR] with j ⟨B, hB, h⟩ hx y hy w hw hlt
    rw [← e0, ← e1] at h
    by_contra hcon
    push Not at hcon
    obtain ⟨p1, p2, p3, -⟩ := hP s t hp _ _ _ hx
    choose! v e h1 h2 using h
    have := Finset.card_le_card_of_injOn (s := B) (t := Finset.range (M + 1)) e (fun b hb => by
        have := hcon _ (comm_of (h1 b hb) (h2 b hb)); simpa [Nat.lt_succ_iff] using this) fun b hb b' hb' he => by
      have := P1801.comm_eq p1 p3 (comm_of (h1 b hb) (h2 b hb)) (comm_of (h1 b' hb') (h2 b' hb')) he
      simpa using congrArg (fun y => y.2.2) this
    rw [Finset.card_range] at this
    omega

/-- **The three facts** from some size on. -/
theorem facts_ev (G : Good p ω c.key.requests m) (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (hC : Chains c) (hS : Steady c) (hP : Plain c) (hp : Ports s t) (M : ℕ) :
    ∀ᶠ j in atTop, Facts c s t M (p.finite j ω) (p.scale j) m := by
  by_cases hf : ∃ᶠ j in atTop, ∃ y, y ∈ Comm c s t (p.finite j ω) (p.scale j) m
  swap
  · filter_upwards [not_frequently.1 hf] with j hj
    exact ⟨fun y hy => (hj ⟨y, hy⟩).elim, fun y hy => (hj ⟨y, hy⟩).elim, fun y hy => (hj ⟨y, hy⟩).elim⟩
  obtain ⟨j0, ⟨y0, hy0⟩, hx0⟩ := (hf.and_eventually hR).exists
  obtain ⟨r, hr, -, ha, hocc, ⟨d0, hd0⟩, -⟩ := comm_data hp hx0 hy0
  obtain ⟨rs, hrs, -⟩ := source_kinds hp hx0 hy0
  have hm := consumer_moves hp hx0 hy0 hr
  have here : ∀ {a}, (∀ j, ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, c.Realized (p.finite j ω) (p.scale j) m → ∃ d, mosaicCaller (p.finite j ω) a = some d) → Here p ω a := fun {a} h => by
    rcases here_or G.line.ready a with h' | h'
    · exact h'
    · obtain ⟨j, ⟨⟨y, hy⟩, hx⟩, hn⟩ := ((hf.and_eventually hR).and_eventually h').exists
      obtain ⟨d, hd⟩ := h j y hy hx
      rw [hn] at hd; cases hd
  have hN : Here p ω (adr c t) := here fun j y hy hx => (comm_data hp hx hy).choose_spec.2.2.2.2.1
  have hT := tall_ev G hR M hN hocc hr hm
  have zero : ∀ {y w : (ℕ × ℕ) × (ℕ × ℕ)}, y.2.2 = 0 → w.2.2 = 0 → pairValue (P1684.nat s.2.2 t.2.2) y - pairValue (P1684.nat s.2.2 t.2.2) w = sgn t.2.2 * sgn s.2.2 * ((w.1.2 : ℤ) - y.1.2) := fun {y w} h h' => by
    have q1 := sgn_nat hp y
    have q2 := sgn_nat hp w
    rw [h] at q1
    rw [h'] at q2
    rcases sgn_cases t.2.2 with e | e <;> rw [e] at q1 q2 ⊢ <;> linarith
  -- a bridge
  by_cases hb : ∃ a ε, r = .bridge a ε
  · obtain ⟨a, ε, rfl⟩ := hb
    -- close slots have equal values
    have near : ∀ᶠ j in atTop, ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, ∀ w ∈ Comm c s t (p.finite j ω) (p.scale j) m, |(y.1.2 : ℤ) - w.1.2| ≤ M →
        pairValue (P1684.nat s.2.2 t.2.2) y = pairValue (P1684.nat s.2.2 t.2.2) w := by
      rcases first_or hS hp with ⟨a0, Z, F⟩ | hO
      · obtain ⟨l, hW⟩ := way_of (F.under hp hx0 hy0)
        have hl : ∀ b ∈ l, ∀ᶠ j in atTop, ∀ σ, (M : ℤ) ≤ sideLen (p.finite j ω) b 0 σ := fun b hb => start_tall G M (here fun j y hy hx => by
          have h1 := ((hW.mem b).1 (List.mem_cons_of_mem _ hb)).1
          obtain ⟨d, hd, -⟩ := P1804.caller_of_rim ((way_rims F hp hx hW hy h1).2 (List.mem_cons_of_mem _ hb))
          exact ⟨d, hd⟩)
        have hl : ∀ᶠ j in atTop, ∀ b ∈ l, ∀ σ, (M : ℤ) ≤ sideLen (p.finite j ω) b 0 σ :=
          ((Finset.eventually_all l.toFinset).2 fun b hb => hl b (List.mem_toFinset.1 hb)).mono fun j hj b hb => hj b (List.mem_toFinset.2 hb)
        filter_upwards [hR, hT, hl] with j hx ⟨h1, h2⟩ h3 y hy w hw hd
        rcases near_common F hW hp hP hx (fun b hb σ => by exact_mod_cast h3 b hb σ) h1 h2 hy hw hd with h | ⟨⟨a', h⟩, -⟩
        · exact h
        · cases hr.symm.trans h
      · filter_upwards [hR, hT] with j hx ⟨h1, h2⟩ y hy w hw hd
        exact near_off hO hp hP hx h2 hy hw hd
    filter_upwards [hR, near] with j hx h1
    have h0 : ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.2.2 = 0 := fun y hy => by
      obtain ⟨-, -, -, -, h | ⟨-, h, -⟩⟩ := P1793.consumer_dep hx.1 hr hp.consumer_kind (comm_data hp hx hy).choose_spec.2.2.2.2.2.2.1 (by simp)
      · exact (h.1 _ _ rfl).elim
      · exact h
    refine ⟨fun y hy w hw h => h1 y hy w hw ?_, fun y hy w hw h h' => .inl (h1 y hy w hw (by rw [abs_le]; constructor <;> omega)), fun y hy w hw h v e _ h2 h3 => ?_⟩
    · rw [zero (h0 y hy) (h0 w hw)] at h
      rcases sgn_cases t.2.2 with e | e <;> rcases sgn_cases s.2.2 with e' | e' <;> rw [e, e', abs_le] at h <;> rw [abs_le] <;> constructor <;> linarith
    · have := zero (h0 y hy) (h0 w hw)
      rw [h, sub_self] at this
      rcases sgn_cases t.2.2 with e | e <;> rcases sgn_cases s.2.2 with e' | e' <;> rw [e, e'] at this <;> omega
  have hb : ∀ a ε, r ≠ .bridge a ε := fun a ε h => hb ⟨a, ε, h⟩
  have hb' : ∀ a ε, (reqs c)[t.1]? ≠ some (.bridge a ε) := fun a ε h => hb a ε (Option.some.inj (hr.symm.trans h))
  rcases first_or hS hp with ⟨a0, Z, F⟩ | hO
  swap
  · filter_upwards [hR, hT] with j hx ⟨_, h2⟩
    have all := off_const hO hp hx hP hb'
    refine ⟨fun y hy w hw _ => all y hy w hw, fun y hy w hw _ _ => .inl (all y hy w hw), fun y hy w hw _ v e hv h3 h4 => ?_⟩
    obtain ⟨b, hb⟩ := fill_off hO hp hP hx hb' hy hw hv h3 h4
    exact ⟨b, comm_of hv hb, all _ (comm_of hv hb) y hy⟩
  obtain ⟨l, hW⟩ := way_of (F.under hp hx0 hy0)
  let A : Prop := firstAt (p.finite j0 ω) (p.scale j0) m (reqs c) t.1 = 0
  have X : Ctx c s t a0 l Z A := by
    refine ⟨hp, F, hW, fun h => first_start h, ⟨r, List.mem_of_getElem? hr, ha ▸ List.prefix_rfl⟩, fun x P m hx => ?_⟩
    exact eat hP hp hx hr hb (same_zero hS hx0 hx hr hm) fun y hy => (way_rims F hp hx hW hy List.prefix_rfl).2 List.mem_cons_self
  have hH : ∀ a ∈ adr c t :: l, Here p ω a := fun a ha => here fun j y hy hx => by
    obtain ⟨d, hd, -⟩ := P1804.caller_of_rim (X.rims hx hy ha).2
    exact ⟨d, hd⟩
  have hL : Line (Link p ω c.key.requests m) (adr c t :: l) := line_of G hR hC hS hx0 X.way fun a ha =>
    ⟨(X.rims hx0 hy0 ha).2, hH a ha, fun h => hocc.up (P1804.under_of_prefix (X.rims hx0 hy0 ha).1 h)⟩
  have hF : ∀ᶠ j in atTop, Wide c t (adr c t :: l) A M (p.finite j ω) (p.scale j) m := by
    obtain ⟨τ, h1, h2⟩ := cut_of_consumer hr hm
    rw [ha] at h1 h2
    filter_upwards [hR, line_free G M hL hH, cut_wide G M hL hH h1] with j hx k1 k2
    refine ⟨k1, fun _ g hg h => ?_⟩
    have k2 := k2 g hg
    unfold lowAt at k2
    rw [low_self, low_self, h2 _ _ hx] at k2
    exact_mod_cast k2 h
  have hl : ∀ᶠ j in atTop, ∀ b ∈ l, ∀ σ, (M : ℤ) ≤ sideLen (p.finite j ω) b 0 σ :=
    ((Finset.eventually_all l.toFinset).2 fun b hb => start_tall G M (hH b (List.mem_cons_of_mem _ (List.mem_toFinset.1 hb)))).mono fun j hj b hb => hj b (List.mem_toFinset.2 hb)
  have hmany : ∀ᶠ j in atTop, (∃ a, (reqs c)[t.1]? = some (.terminal a .start)) → ∀ y ∈ Comm c s t (p.finite j ω) (p.scale j) m, ∀ w ∈ Comm c s t (p.finite j ω) (p.scale j) m, y.1.2 < w.1.2 →
      ∃ z ∈ Comm c s t (p.finite j ω) (p.scale j) m, M < z.1.2 := by
    by_cases h : ∃ a, (reqs c)[t.1]? = some (.terminal a .start)
    · obtain ⟨a, h⟩ := h
      exact (many_ev G hR hP hp M hrs h).mono fun j hj _ => hj
    · exact .of_forall fun j h' => (h h').elim
  filter_upwards [hR, hT, hF, hl, hmany] with j hx ⟨h1, h2⟩ h3 h4 h5
  refine ⟨fun y hy w hw h => far_eq X hx hP h3 hy hw h, fun y hy w hw h h' => ?_, fun y hy w hw h v e hv k1 k2 => ?_⟩
  · rcases near_common F hW hp hP hx (fun b hb σ => by exact_mod_cast h4 b hb σ) h1 h2 hy hw (by rw [abs_le]; constructor <;> omega) with k | ⟨k, k1, k2⟩
    · exact .inl k
    · obtain ⟨z, hz, hz'⟩ := h5 k y hy w hw h
      exact .inr ⟨z, hz, by omega, k2 z hz w hw (by omega) (by omega)⟩
  · rcases far X hx h3 hy hw (by rw [h]; simp) with k | ⟨cy, cw, k⟩
    · rw [same_slot hP hp hx hy hw k] at k1; omega
    · obtain ⟨b, hb⟩ := fill_common F hW hp hx h1.alive hb' (same_zero hS hx0 hx hr hm) hy hw h cy cw k hv k1 k2
      have hu := comm_of hv hb
      exact ⟨b, hu, X.between hx hy hw hu k1.le k2.le k cy cw⟩

end CriticalFK.P2204
