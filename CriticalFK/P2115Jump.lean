import CriticalFK.P2115Fall
import CriticalFK.P1647Jump
import CriticalFK.P1649Jump

/-! P2115: names of both lists, and what both sequences say about a designated jump: the step, the state, the kind and the side. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.P2115.Duo
open I01 S08 P965 P873 P872 P1514 P1649 P1995
open P2069 (Stage Tick Loc Spot)
open P865 (isRing)

variable {D : Duo} {n : Bool × ℕ → S12.Address} {τ τ' : Tick}

/-! ### The two lists -/

theorem partner {i : ℕ} {r : MosaicRequest} (b b' : Bool) (h : (mosaicRequests (D.A b).h)[i]? = some r) : ∃ r', (mosaicRequests (D.A b').h)[i]? = some r' := by
  have hl : ∀ b, (mosaicRequests (D.A b).h).length = (mosaicRequests (D.A false).h).length := fun b => by cases b; exacts [rfl, D.form.length]
  have := (List.getElem?_eq_some_iff.1 h).1
  exact ⟨_, List.getElem?_eq_getElem (by rw [hl b', ← hl b]; exact this)⟩

/-- Same request number, both lists: same kind, and names agree. -/
theorem same_kind {i : ℕ} {r r' : MosaicRequest} (b b' : Bool) (h : (mosaicRequests (D.A b).h)[i]? = some r) (h' : (mosaicRequests (D.A b').h)[i]? = some r') :
    r'.address.length = r.address.length ∧ r'.isJump = r.isJump ∧ P866.moves r' = P866.moves r ∧ isRing r' = isRing r ∧ P866.explores r' = P866.explores r ∧ r'.isChunk = r.isChunk ∧ r'.isSweep = r.isSweep := by
  have key : ∀ {r r' : MosaicRequest}, SameRequest r r' → r'.isJump = r.isJump ∧ P866.moves r' = P866.moves r ∧ isRing r' = isRing r ∧ P866.explores r' = P866.explores r ∧ r'.isChunk = r.isChunk ∧ r'.isSweep = r.isSweep := by
    intro r r' hs
    cases r <;> cases r' <;> simp only [SameRequest] at hs
    case terminal.terminal t _ t' => cases t <;> cases t' <;> simp only [SameTime] at hs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases b <;> cases b'
  · cases h.symm.trans h'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have := D.form.form i r r' h h'; exact ⟨this.2.2, key this.1⟩
  · have := D.form.form i r' r h' h; obtain ⟨a1, a2, a3, a4, a5, a6⟩ := key this.1; exact ⟨this.2.2.symm, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm, a6.symm⟩
  · cases h.symm.trans h'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The caller (i,k) on one side. -/
def nm (D : Duo) (b : Bool) (i k : ℕ) : S12.Address := ((D.A b).stage 0).addr i k

theorem nm_eq {b : Bool} {i : ℕ} {r : MosaicRequest} (h : (mosaicRequests (D.A b).h)[i]? = some r) (k : ℕ) : D.nm b i k = r.address.take k := by
  have h' : ((D.A b).stage 0).req i = some r := h
  unfold nm Stage.addr; rw [h']; rfl

theorem name_at (b : Bool) (i k j : ℕ) : D.name i k (b,j) = D.nm b i k := rfl

theorem names_iff {i i' k k' : ℕ} {r r' : MosaicRequest} (b b' : Bool) (h : (mosaicRequests (D.A b).h)[i]? = some r) (h' : (mosaicRequests (D.A b).h)[i']? = some r') (hk : k ≤ r.address.length)
    (hk' : k' ≤ r'.address.length) : D.nm b' i k = D.nm b' i' k' ↔ D.nm b i k = D.nm b i' k' := by
  have base : ∀ b, (D.nm b i k = D.nm b i' k' ↔ D.nm false i k = D.nm false i' k') := fun c => by
    cases c
    · rfl
    obtain ⟨s, hs⟩ := partner b false h
    obtain ⟨s', hs'⟩ := partner b false h'
    obtain ⟨u, hu⟩ := partner b true h
    obtain ⟨u', hu'⟩ := partner b true h'
    rw [nm_eq hs, nm_eq hs', nm_eq hu, nm_eq hu']
    exact D.form.names i i' s s' u u' hs hs' hu hu' k (by rw [(same_kind b false h hs).1]; exact hk) k' (by rw [(same_kind b false h' hs').1]; exact hk')
  rw [base b', ← base b]

/-- A request of the caller (i,k) on one side is one on the other side. -/
theorem owner {i k i' : ℕ} {r r' : MosaicRequest} {b : Bool} (b' : Bool) (h : (mosaicRequests (D.A false).h)[i]? = some r) (hk : k ≤ r.address.length) (h' : (mosaicRequests (D.A b).h)[i']? = some r')
    (ha : r'.address = D.nm b i k) : ∃ s, (mosaicRequests (D.A b').h)[i']? = some s ∧ s.address = D.nm b' i k ∧ s.isJump = r'.isJump ∧ P866.moves s = P866.moves r' ∧ isRing s = isRing r' ∧
      P866.explores s = P866.explores r' ∧ s.isChunk = r'.isChunk := by
  obtain ⟨s, hs⟩ := partner b b' h'
  obtain ⟨u, hu⟩ := partner false b h
  have k1 := same_kind b b' h' hs
  have k2 := same_kind false b h hu
  refine ⟨s, hs, ?_, k1.2.1, k1.2.2.1, k1.2.2.2.1, k1.2.2.2.2.1, k1.2.2.2.2.2.1⟩
  have := (names_iff b b' (k := r'.address.length) (k' := k) h' hu le_rfl (by rw [k2.1]; exact hk)).2 (by rw [nm_eq h', List.take_length, ha])
  rw [nm_eq hs, ← k1.1, List.take_length] at this
  exact this

theorem tick_both (hn : D.Cal n) {b : Bool} (h : ∀ j, (D.Z (b,j)).IsTick (n (b,j)) τ) : ∀ᶠ z in D.F, (D.Z z).IsTick (n z) τ := by
  obtain ⟨i, k, r, hr, hk, rfl⟩ := hn
  refine D.ev.2 fun b' => .of_forall fun j => ?_
  cases τ with
  | start => trivial
  | first i' =>
    obtain ⟨r', h1, h2, h3⟩ := h j
    obtain ⟨s, k1, k2, k3, k4, -⟩ := owner b' hr hk h1 h2
    exact ⟨s, k1, k2, k4.trans h3⟩
  | last i' =>
    obtain ⟨r', h1, h2, h3⟩ := h j
    obtain ⟨s, k1, k2, k3, k4, -⟩ := owner b' hr hk h1 h2
    exact ⟨s, k1, k2, k4.trans h3⟩

/-- The caller n has the jump request number i. -/
def Jmp (D : Duo) (n : Bool × ℕ → S12.Address) (i : ℕ) : Prop := ∀ z, P2069.Mine (D.Z z) i (n z)

theorem jmp_both (hn : D.Cal n) {i : ℕ} {b : Bool} (h : P2069.Mine ((D.A b).stage 0) i (n (b,0))) : D.Jmp n i := by
  obtain ⟨i₀, k, r, hr, hk, rfl⟩ := hn
  rintro ⟨b', j⟩
  obtain ⟨r', h1, h2, h3⟩ := h
  obtain ⟨s, k1, k2, k3, -⟩ := owner b' hr hk h1 h2
  exact ⟨s, k1, k2, k3.trans h3⟩

theorem moves_of {r : MosaicRequest} (h : r.isJump = true) : P866.moves r = true ∧ P866.explores r = true := by cases r <;> first | exact ⟨rfl, rfl⟩ | cases h

theorem Jmp.ticks {i : ℕ} (H : D.Jmp n i) : (∀ᶠ z in D.F, (D.Z z).IsTick (n z) (.first i)) ∧ ∀ᶠ z in D.F, (D.Z z).IsTick (n z) (.last i) :=
  ⟨.of_forall fun z => let ⟨r, h1, h2, h3⟩ := H z; ⟨r, h1, h2, (moves_of h3).1⟩, .of_forall fun z => let ⟨r, h1, h2, h3⟩ := H z; ⟨r, h1, h2, (moves_of h3).1⟩⟩

theorem Jmp.cuts {i : ℕ} (H : D.Jmp n i) : D.Cut n (D.tick (.first i)) ∧ D.Cut n (D.tick (.last i)) := ⟨⟨_, rfl, H.ticks.1⟩, ⟨_, rfl, H.ticks.2⟩⟩

theorem Jmp.reader {i : ℕ} (hn : D.Cal n) (H : D.Jmp n i) : D.Rd n := ⟨hn, .of_forall fun z => let ⟨r, h1, h2, h3⟩ := H z; ⟨i, r, h1, h2, (moves_of h3).2⟩⟩

/-- The caller of a request of the first list. -/
theorem cal_of {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) : D.Cal (D.name i r.address.length) := ⟨i, _, r, hr, le_rfl, rfl⟩

theorem name_full {i : ℕ} {r r' : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) {b : Bool} (h' : (mosaicRequests (D.A b).h)[i]? = some r') (j : ℕ) :
    D.name i r.address.length (b,j) = r'.address := by
  rw [name_at, nm_eq h', ← (same_kind false b hr h').1, List.take_length]

theorem jmp_of {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) (hj : r.isJump = true) : D.Jmp (D.name i r.address.length) i :=
  jmp_both (cal_of hr) (b := false) ⟨r, hr, (name_full hr hr 0).symm, hj⟩

/-! ### The data of a jump -/

/-- State and event at the jump number i. -/
def Ev (D : Duo) (n : Bool × ℕ → S12.Address) (i : ℕ) (z : Bool × ℕ) (y : PeelState (ST1.representative (D.Z z).x.2.1.1.1)) (e : PeelEvent (ST1.representative (D.Z z).x.2.1.1.1)) : Prop :=
  P965.jumpAt (D.Z z).x (D.Z z).P (D.Z z).h (D.Z z).m (n z) i y e

/-- What one side knows of a jump. -/
theorem jump_side {b : Bool} {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests (D.A b).h)[i]? = some r) (hj : r.isJump = true) : ∀ᶠ j in atTop,
    ((D.A b).stage j).first i = requestStep ((D.A b).stage j).x ((D.A b).stage j).P (mosaicRequests (D.A b).h) (D.A b).m r.address (.beforeJump i) ∧
    ((D.A b).stage j).last i = ((D.A b).stage j).first i + 1 ∧
    (designatedStep ((D.A b).stage j).x ((D.A b).stage j).P (mosaicRequests (D.A b).h) (D.A b).m r.address i).isSome ∧
    ∀ y e, P965.jumpAt ((D.A b).stage j).x ((D.A b).stage j).P (D.A b).h (D.A b).m r.address i y e → P866.jumpEvent ((D.A b).stage j).code ((D.A b).stage j).x ((D.A b).stage j).P (D.A b).m i = some e := by
  filter_upwards [(D.E b).late.legal.at hr] with j hv
  obtain ⟨f, ε, hf⟩ : ∃ f ε, jumpOf r = some (f,ε) := by cases r <;> first | exact ⟨_, _, rfl⟩ | cases hj
  have key : (mosaicJump ((D.A b).stage j).x r.address ((D.A b).stage j).P ε f (((D.A b).stage j).m.2[i]?.getD 0)).isSome = true := by
    cases r <;> simp only [jumpOf, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hf <;> obtain ⟨rfl, rfl⟩ := hf <;> exact P1311.jump_piece rfl hv
  obtain ⟨⟨k, e⟩, he⟩ := Option.isSome_iff_exists.1 key
  obtain ⟨h1, h2, h5⟩ := P2110.jump_steps (S := (D.A b).stage j) hr hf he
  obtain ⟨h3, h4⟩ := P2110.designated_eq (S := (D.A b).stage j) hr hf he
  obtain ⟨k', h6, -⟩ := P1644.jump_ok hr rfl hj hv
  refine ⟨h1.trans h3.symm, h2.trans (by rw [h1]), Option.isSome_iff_exists.2 ⟨k', h6⟩, fun y e' hy => ?_⟩
  have h7 : (mosaicTrace ((D.A b).stage j).x r.address)[k]? = some e := by
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 he
    obtain ⟨e₁, h8, h9⟩ := Option.bind_eq_some_iff.1 h
    cases h9; exact h8
  have h8 := hy.2
  rw [show requestStep ((D.A b).stage j).x ((D.A b).stage j).P (mosaicRequests (D.A b).h) (D.A b).m r.address (.beforeJump i) = k from h3, h7] at h8
  cases h8; exact h5

/-- **State, step and end of a designated jump**, in both sequences. -/
theorem jump_ev (hn : D.Cal n) {i : ℕ} (H : D.Jmp n i) : ∀ᶠ z in D.F, D.tick (.last i) z = D.tick (.first i) z + 1 ∧
    D.tick (.first i) z = requestStep (D.Z z).x (D.Z z).P (mosaicRequests (D.Z z).h) (D.Z z).m (n z) (.beforeJump i) ∧
    D.tick (.last i) z = requestStep (D.Z z).x (D.Z z).P (mosaicRequests (D.Z z).h) (D.Z z).m (n z) (.afterJump i) ∧
    ∃ c y e, mosaicCaller (D.Z z).x (n z) = some c ∧ 0 < (mosaicTrace (D.Z z).x (n z)).length ∧ D.Ev n i z y e ∧ IsPeelEvent (D.Z z).x.2.1 y e ∧
      mosaicState (D.Z z).x (n z) (D.tick (.first i) z) = some y ∧ (mosaicTrace (D.Z z).x (n z))[D.tick (.first i) z]? = some e ∧
      mosaicState (D.Z z).x (n z) (D.tick (.last i) z) = some e.after := by
  obtain ⟨i₀, k, r₀, hr₀, hk, rfl⟩ := hn
  refine of_top fun b => ?_
  obtain ⟨r, h1, h2, h3⟩ := H (b,0)
  have h1' : (mosaicRequests (D.A b).h)[i]? = some r := h1
  filter_upwards [jump_side h1' h3, P1647.jump_facts (D.E b).seen h1' rfl h3] with j ⟨k1, k2, k0, _⟩ ⟨c, y, e, k3, k4, k5, k6, _⟩
  have ha : D.name i₀ k (b,j) = r.address := h2.symm
  rw [ha]
  obtain ⟨y', hy', hp, -, -, hw⟩ := step_data k3 k6.2
  cases k6.1.symm.trans hy'
  have e1 : D.tick (.first i) (b,j) = requestStep (D.Z (b,j)).x (D.Z (b,j)).P (mosaicRequests (D.Z (b,j)).h) (D.Z (b,j)).m r.address (.beforeJump i) := k1
  have e2 : D.tick (.last i) (b,j) = D.tick (.first i) (b,j) + 1 := k2
  refine ⟨e2, e1, ?_, c, y, e, k3, k4, ?_, hp, ?_, ?_, ?_⟩
  · rw [e2, e1]; exact (P1645.after_eq k5).symm
  · unfold Ev; rw [ha]; exact k6
  · rw [e1]; exact k6.1
  · rw [e1]; exact k6.2
  · rw [e2, e1]; exact hw

/-- **Kind and side of a designated jump** are the same in both sequences; the kind is the kind of the request. -/
theorem jump_kind (hn : D.Cal n) {i : ℕ} (H : D.Jmp n i) {r : MosaicRequest} (hr : (mosaicRequests (D.A false).h)[i]? = some r) :
    (isRing r = true ∧ ∃ σ, ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ runs, e.step = .face σ runs ∧ 3 ≤ runs.length) ∨
    (isRing r = false ∧ ∃ σ, ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ k, e.step = .bridge σ k) := by
  obtain ⟨r', hr', -, hj⟩ := H (false,0)
  cases hr.symm.trans (show (mosaicRequests (D.A false).h)[i]? = some r' from hr')
  -- the side is the same
  have side : ∃ σ : F14.Side, ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → e.step.side = σ := by
    have key : Settles D.F fun z => ∀ y e, D.Ev n i z y e → e.step.side = .left := by
      refine settle ?_
      have hw : ∀ᶠ j in (D.U : Filter ℕ), _ := D.up (D.walk.mono fun j w => w.side i r hr hj)
      obtain ⟨s, hs, hs', hj'⟩ := H (true,0)
      have all := pair (jump_ev hn H)
      obtain ⟨i₀, k, r₀, hr₀, hk, rfl⟩ := hn
      obtain ⟨u, hu, hu', -⟩ := H (false,0)
      cases hr.symm.trans (show (mosaicRequests (D.A false).h)[i]? = some u from hu)
      filter_upwards [hw, D.up (jump_side hr hj), D.up (jump_side (show (mosaicRequests (D.A true).h)[i]? = some s from hs) hj'), all] with j w a1 a2 ⟨⟨_, _, _, c, y, e, _, _, h1, _⟩, ⟨_, _, _, c', y', e', _, _, h1', _⟩⟩
      have b1 := a1.2.2.2 y e (by unfold Ev at h1; rwa [show D.name i₀ k (false,j) = r.address from hu'.symm] at h1)
      have b2 := a2.2.2.2 y' e' (by unfold Ev at h1'; rwa [show D.name i₀ k (true,j) = s.address from hs'.symm] at h1')
      have w1 : (P866.jumpEvent ((D.A false).stage j).code ((D.A false).stage j).x ((D.A false).stage j).P (D.A false).m i).map (·.step.side) =
        (P866.jumpEvent ((D.A true).stage j).code ((D.A true).stage j).x ((D.A true).stage j).P (D.A true).m i).map (·.step.side) := w
      rw [b1, b2] at w1
      have w2 : e.step.side = e'.step.side := Option.some.inj w1
      have un : ∀ {z y₁ e₁ y₂ e₂}, D.Ev (D.name i₀ k) i z y₁ e₁ → D.Ev (D.name i₀ k) i z y₂ e₂ → e₁ = e₂ := fun h h' => Option.some.inj (h.2.symm.trans h'.2)
      constructor
      · intro h y₂ e₂ h2; rw [un h2 h1', ← w2]; exact h y e h1
      · intro h y₂ e₂ h2; rw [un h2 h1, w2]; exact h y' e' h1'
    rcases key with h | h
    · exact ⟨.left, h⟩
    · refine ⟨.right, h.mono fun z h y e h1 => ?_⟩
      by_contra h2
      refine h fun y' e' h1' => ?_
      cases h1.2.symm.trans h1'.2
      cases hs : e.step.side
      · rfl
      · exact absurd hs h2
  obtain ⟨σ, hσ⟩ := side
  have kinds : ∀ b, ∃ s, (mosaicRequests (D.A b).h)[i]? = some s ∧ s.address = n (b,0) ∧ s.isJump = true ∧ isRing s = isRing r := fun b => by
    obtain ⟨s, h1, h2, h3⟩ := H (b,0)
    exact ⟨s, h1, h2, h3, (same_kind false b hr h1).2.2.2.1⟩
  have cn : ∀ b j, n (b,j) = n (b,0) := by obtain ⟨i₀, k, r₀, hr₀, hk, rfl⟩ := hn; exact fun b j => rfl
  cases hR : isRing r
  · refine .inr ⟨rfl, σ, ?_⟩
    have : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ s k, e.step = .bridge s k := of_top fun b => by
      obtain ⟨s, h1, h2, h3, h4⟩ := kinds b
      rw [hR] at h4
      obtain ⟨a, ε, rfl⟩ : ∃ a ε, s = .bridge a ε := by cases s <;> first | exact ⟨_, _, rfl⟩ | (cases h3; done) | cases h4
      filter_upwards [(D.E b).late.legal.at h1, jump_side h1 h3] with j hv a1 y e h5
      obtain ⟨e₁, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 := h5.2
      rw [cn, ← h2] at k3
      have k4 : (readMosaicPiece ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (mosaicRequests (D.A b).h) (D.A b).m i (.bridge a ε)).first = ((D.A b).stage j).first i := by
        unfold Stage.first; rw [P2110.piece_eq (S := (D.A b).stage j) h1]; rfl
      rw [k4, a1.1] at k1
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨s, k, rfl⟩
      | face s runs => exact (k2 s runs hs).elim
    filter_upwards [this, hσ] with z h1 h2 y e h3
    obtain ⟨s, k, h4⟩ := h1 y e h3
    have := h2 y e h3
    rw [h4] at this
    exact ⟨k, by rw [h4, ← this]; rfl⟩
  · refine .inl ⟨rfl, σ, ?_⟩
    have : ∀ᶠ z in D.F, ∀ y e, D.Ev n i z y e → ∃ s runs, e.step = .face s runs ∧ 3 ≤ runs.length := of_top fun b => by
      obtain ⟨s, h1, h2, h3, h4⟩ := kinds b
      obtain ⟨s₁, hs₁⟩ := P1647.ring_side (D.E b).seen h1 rfl h3 (h4.trans hR)
      filter_upwards [hs₁, P1647.ring_big (D.E b).seen h1 rfl h3 3] with j a1 a2 y e h5
      have h6 : P965.jumpAt ((D.A b).p.finite j (D.A b).ω) ((D.A b).p.scale j) (D.A b).h (D.A b).m s.address i y e := by
        have := h5; unfold Ev at this; rwa [cn, ← h2] at this
      obtain ⟨runs, h7⟩ := a1 y e h6
      exact ⟨s₁, runs, h7, a2 y e _ _ h6 h7⟩
    filter_upwards [this, hσ] with z h1 h2 y e h3
    obtain ⟨s, runs, h4, h5⟩ := h1 y e h3
    have := h2 y e h3
    rw [h4] at this
    exact ⟨runs, by rw [h4, ← this]; rfl, h5⟩

end CriticalFK.P2115.Duo
