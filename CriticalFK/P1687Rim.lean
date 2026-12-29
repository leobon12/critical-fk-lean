import CriticalFK.P1687Star

/-! P1687: the labels of a list on the rim and on the sides of a caller are arcs whose ends are EARLY readings; then a window of bounded width around
the length after a designated bridge lies in one arc or in none. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P1680 (Parent)
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ} {T : ℕ → List (ℕ × ℕ)}
  {e : MosaicTime → Prop} {K : (ℕ → ℤ) → Prop}

/-- The labels of `T` on the rim of `n` are arcs with ends in `K`. -/
structure RimK (p : PrimaryData Ω) (ω : Ω) (K : (ℕ → ℤ) → Prop) (T : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (T j)) c.disk
  rim : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 K τ fun j k d => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (T j) k d

/-- The labels of `T` on the sides of `n` at the time `t` are arcs with ends in `K`. -/
structure SideK (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (K : (ℕ → ℤ) → Prop) (T : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) :
    Prop where
  live : Live p ω h m n t
  old : ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (T j)) z.disk
  side : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 K τ fun j k d => AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (T j) k d

theorem old_side (e0 : e .start) (s : F14.Side) : Old p ω h m n e fun j => (sideLen (p.finite j ω) n 0 s : ℤ) :=
  (Old.low (s := s) (IsCut.start (h := h)) .start e0 e0).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self]; rfl)

theorem old_len {t : MosaicTime} (ht : IsCut h n t) (et : e t) (s : F14.Side) : Old p ω h m n e fun j => (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) :=
  (Old.low (s := s) ht ht et et).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self])

theorem old_rim (S : Spot p ω h m) (hn : Here p ω n) (e0 : e .start) : Old p ω h m n e fun j => rimLen (p.finite j ω) n := by
  have C := clsOld S.env.set n e
  exact C.congr (C.addc (C.add (old_side e0 .left) (old_side e0 .right)) 2) ((rim_ev S.s3.ready hn).mono fun j hj => hj.1.symm)

theorem old_target (S : Spot p ω h m) (hn : Here p ω n) (e0 : e .start) : Old p ω h m n e fun j => targetAt (p.finite j ω) n := by
  have C := clsOld S.env.set n e
  obtain ⟨κ, h1, hκ⟩ := target_eq S hn
  rcases h1 with rfl | rfl
  · exact C.congr (C.addc (C.add .source (old_side e0 .left)) 1) (hκ.mono fun j hj => by rw [hj]; ring)
  · exact C.congr (C.sub (C.addc (C.add .source (old_side e0 .left)) 1) (old_rim S hn e0)) (hκ.mono fun j hj => by rw [hj]; ring)

/-- **From the rim to the sides at the start.** -/
theorem RimK.start (S : Spot p ω h m) (e0 : e .start) (A : RimK p ω (Old p ω h m n e) T n) : SideK p ω h m (Old p ω h m n e) T n .start := by
  have C := clsOld S.env.set n e
  have hn : Here p ω n := A.live.mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩
  have hT := old_target S hn e0
  have hN := old_rim S hn e0
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z ∧ z.disk = c.disk ∧
      OldBoundary (Lb (T j)) c.disk := by
    filter_upwards [A.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, h4⟩ := rim_of h1 h2
    exact ⟨c, z, h1, h2, R.state, R, h4, h3⟩
  obtain ⟨τ, hτ, a⟩ := A.rim
  have some_iff : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {k d : ℤ}, mosaicCaller (p.finite j ω) n = some c →
      ((∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (T j) k d) ↔ Rel c.disk.boundary (T j) k d) := by
    intro j c k d hc
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩
  refine ⟨both.mono fun j ⟨c, z, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩, ?_, fun s => ?_⟩
  · filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩
    exact ⟨z, h3, by dsimp only; rw [h4]; exact h5⟩
  · have base : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ ∃ u, Old p ω h m n e u ∧ ∀ (j : ℕ) (k : ℤ), pos (targetAt (p.finite j ω) n) s k = u j + ρ * k := by
      cases s with
      | left => exact ⟨-1, .inr rfl, _, C.addc hT (-1), fun j k => by simp only [pos]; ring⟩
      | right => exact ⟨1, .inl rfl, _, C.addc hT 1, fun j k => by simp only [pos]; ring⟩
    obtain ⟨ρ, hρ, u, hu, e⟩ := base
    have hτρ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
    refine ⟨τ * ρ, hτρ, ((((a.move C hρ hτ hu).or ((a.move C hρ hτ (C.add hu hN)).or (a.move C hρ hτ (C.sub hu hN)))).ge C
      (C.const 0)).lt C (old_side e0 s)).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ k d
    rw [AtS.iff h3, R.start_side, some_iff h1, some_iff h1, some_iff h1, e]
    rw [show u j + rimLen (p.finite j ω) n + ρ * k = u j + ρ * k + rimLen (p.finite j ω) n by ring,
      show u j - rimLen (p.finite j ω) n + ρ * k = u j + ρ * k - rimLen (p.finite j ω) n by ring]

/-- **Later cuts.** -/
theorem SideK.later (S : Spot p ω h m) {t t' : MosaicTime} (A : SideK p ω h m (Old p ω h m n e) T n t) (ht : IsCut h n t) (ht' : IsCut h n t') (et : e t) (et' : e t')
    (hl : Live p ω h m n t') (hle : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n t' j) : SideK p ω h m (Old p ω h m n e) T n t' := by
  have C := clsOld S.env.set n e
  have both : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some w ∧
      stp p ω h m n t j ≤ stp p ω h m n t' j ∧ OldBoundary (Lb (T j)) z.disk := by
    filter_upwards [A.live, hl, hle, A.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6
    exact ⟨c, z, w, h1, h2, h3, h4, h5, (AtS.iff h3).1 h6⟩
  refine ⟨hl, ?_, fun s => ?_⟩
  · filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩
    exact ⟨w, h4, old_state h1 h5 h3 h4 h6⟩
  · obtain ⟨τ, hτ, a⟩ := A.side s
    refine ⟨τ, hτ, (a.lt C (Old.low (s := s) ht ht' et et')).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ k d
    rw [AtS.iff h3, AtS.iff h4, side_later h1 h2 h5 h3 h4 h6]
    rfl

/-- **From a caller to the rim of a child**, with early readings of the child. -/
theorem child_rimK (S : Spot p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n₁) (hj : r.isJump = true)
    (A : Anch p ω h m T n₁ (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n₁ n i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n).length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n₁ i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n₁ i z e → ∃ s k, e.step = .bridge s k) : RimK p ω (Old p ω h m n e) T n := by
  have R := A.child S.env.set hr ha hj hb hl hk
  have Z := S.env.set
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n₁ = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n₁ i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n = some c' ∧ c'.disk = e.child ∧
      OldBoundary (Lb (T j)) z.disk ∧ OldBoundary (Lb (T j)) e.child := by
    filter_upwards [hb, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h6, oldBoundary_sub h6 hf he⟩
  refine ⟨R.live, ?_⟩
  rcases hk with hk | hk
  · refine ⟨1, .inl rfl, .none ?_⟩
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h7, h8⟩ h9 k d ⟨c'', h10, h11⟩
    cases h4.symm.trans h10
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    rw [h5] at h11
    obtain ⟨q, v, b, -, -, h12, h13⟩ := h11
    obtain ⟨d', hd', h14⟩ := slot_of (List.mem_of_getElem? h12)
    have hm : v ∈ Lb (T j) := List.mem_map.2 ⟨_, h13, rfl⟩
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d', hd', h14⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side Z hr ha hj (by
      filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h2
      exact ⟨c, z, e, s, k, h1, h2, h3⟩) (born_designated Z.ready hb)
    have C := clsOld Z n e
    have H : Parent p ω h m n₁ n := ⟨i, r, hr, ha, hj, by
      filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h1.1
      exact ⟨z, e, s, k, h1, h3⟩⟩
    obtain ⟨τ, hτ, a⟩ := A.side s
    have hH : Old p ω h m n e _ := .up H (seen_len (p := p) (ω := ω) (m := m) (.before hr ha hj) s)
    have hN : Old p ω h m n e fun j => rimLen (p.finite j ω) n := rim_up Z.ready H
    have hu : Old p ω h m n e fun j => start (sideLen (p.finite j ω) n₁ (stp p ω h m n₁ (.beforeJump i) j) s) (rimLen (p.finite j ω) n) s := by
      cases s with
      | left => exact C.addc hH (-1)
      | right => exact C.sub hH hN
    have hρ : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
    refine ⟨τ * dir s, by rcases hτ with rfl | rfl <;> rcases hρ with h | h <;> simp [h],
      (((a.mono fun y hy => Old.up H hy).move C hρ hτ hu).ge C (C.const 0)).lt C hN |>.congr ?_⟩
    filter_upwards [both, hs] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h7, h8⟩ h9 k d
    obtain ⟨q, hq⟩ := h9 z e h2
    have h10 : rimLen (p.finite j ω) n = q := by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
    rw [AtS.iff h2.1, h10, sideLen_eq h2.1, ← child_rel h3 hq]
    constructor
    · exact fun h => ⟨c', h4, by rwa [h5]⟩
    · rintro ⟨c'', h11, h12⟩; cases h4.symm.trans h11; rwa [h5] at h12

/-- The birth of a named child in front of a request below it. -/
theorem birth_ev (E : Env p ω h m) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ Live p ω h m n (.beforeJump i) ∧
      (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s) ∧
      (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e) ∧
      ((∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
        ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) := by
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request (typ_of E.set) E.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ OfKind true s) := by
    filter_upwards [hb, trace_pos E (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  refine ⟨i, r, hi, ha, hjmp, ?_, hb, born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩, ?_⟩
  · filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  by_cases hk : OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- **From an anchor to the rim of a child.** -/
theorem kid_rimK (S : Spot p ω h m) {t : MosaicTime} (A : Anch p ω h m T n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    RimK p ω (Old p ω h m (P873.child n s) e) T (P873.child n s) := by
  have E := S.env
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hl, hb, born, hk⟩ := birth_ev E hj h0 hf hu
  have hc : IsCut h n (.beforeJump i) := .before hi ha hjmp
  have B := A.move E.set hc hl (fun s => E.tops n _ _ s A.cut hc) (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  exact child_rimK S hi ha hjmp B born ((trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) hk

/-- **A line of children from a rim.** -/
theorem down_rimK (S : Spot p ω h m) {b : S12.Address} (hu : Under b n) (hne : b ≠ n) (A : RimOK p ω h m T b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n r0.address) :
    RimK p ω (Old p ω h m n e) T n := by
  have E := S.env
  rcases Relation.ReflTransGen.cases_tail hu with h1 | ⟨v, h1, s, rfl⟩
  · exact (hne h1.symm).elim
  have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
  refine kid_rimK S ((A.down E h1 hj h0 hf (.head ⟨s, rfl⟩ hr)).anch E.set) hj h0 hf hr ?_
  rcases order (typ_of E.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
  · exact .inl k
  · exact .inr k
  · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

/-- **From an anchor above** to the rim. -/
theorem above_rimK (S : Spot p ω h m) {b : S12.Address} {t : MosaicTime} (A : Anch p ω h m T b t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child b s) n) (hr : Under n r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m b t j < birthStep (p.finite j ω) b s) ∨ ∀ᶠ j in atTop, stp p ω h m b t j = birthStep (p.finite j ω) b s) :
    RimK p ω (Old p ω h m n e) T n := by
  by_cases he : P873.child b s = n
  · subst he; exact kid_rimK S A hj h0 hf hr ho
  · exact down_rimK S hu he (A.kid S.env hj h0 hf (hu.trans hr) ho) hj h0 hf hr

end CriticalFK.P1687
