import CriticalFK.P2268Own

/-! P2268, part 4, children. `child_of`: the rim of a child in terms of the labels just before the jump. `kid_of`: a named child of the caller of a passage, born at the end of the passage or later (`P2264.RimC`).
`base_kid`, `root_down`: the labels near the root of the rim of a child are one run or none. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2268
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2264
open P873 (IsCentral)
open P2254 (Clear Wn lw lows_clear)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- No label on the rim. -/
theorem none_both (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ Set.range c.disk.dart, sideNumber d ∉ Lb (S j)) : RimC p ω h m S n ∧ Tap p.scale fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d := by
  refine ⟨.none hl, 1, one_pos, .inl ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d _ _ ⟨q, v, e, _, _, h5, h6⟩
  rw [rimB_eq h1] at h5
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

/-- **The rim of a child**: `P2264.Base.child`, from what is seen just before the jump: arcs (`Anch`), near the top of the left side and near the landing on the right side (`Tap`). -/
theorem child_of (Z : Sure p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Anch p ω h m S n (.beforeJump i)) (hT : Tap p.scale fun j k d => AtS p ω h m n (.beforeJump i) j fun z => Rel (z.frame.sideList .left) (S j) (lw p ω h m n .left (.beforeJump i) (.beforeJump i) j - 1 + -1 * k) d)
    (hL : (∀ᶠ j in atTop, lw p ω h m n .right (.afterJump i) (.afterJump i) j < lw p ω h m n .right (.beforeJump i) (.beforeJump i) j) →
      Tap p.scale fun j k d => AtS p ω h m n (.beforeJump i) j fun z => Rel (z.frame.sideList .right) (S j) (lw p ω h m n .right (.afterJump i) (.afterJump i) j + 2 + 1 * k) d) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) :
    RimC p ω h m S n' ∧ Tap p.scale fun j k d => Rel (rimB (p.finite j ω) n') (S j) k d := by
  have hP := Z.gen.scale
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have hd := born_designated Z.gen.env.set.ready hb
  rcases hk with hk | hk
  · refine none_both ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  obtain ⟨s, hs⟩ := bridge_side Z.gen.env.set hi ha hj (by
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h2
    exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
  have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
  have H : Parent p ω h m n n' := ⟨i, r, hi, ha, hj, by
    filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
    obtain ⟨s, k, h3⟩ := h9 z e h1.1
    exact ⟨z, e, s, k, h1, h3⟩⟩
  -- the rim in heights of the side
  have num : ∀ᶠ j in atTop, ∃ z, ∃ q : ℕ, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧ rimLen (p.finite j ω) n' = q ∧
      lw p ω h m n s (.beforeJump i) (.beforeJump i) j = (z.frame.sideList s).length ∧ lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 + q = (z.frame.sideList s).length ∧
      ∀ k d, Rel (rimB (p.finite j ω) n') (S j) k d ↔ (Rel (z.frame.sideList s) (S j) (P1647.start (z.frame.sideList s).length q s + dir s * k) d ∧ 0 ≤ k) ∧ k < q := by
    filter_upwards [both, hs, hd] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
    obtain ⟨q, hq⟩ := h9 z e h2
    obtain ⟨-, k1, -⟩ := bridge_eats h1 (List.length_pos_of_mem (List.mem_of_getElem? h2.2)) h2.1 h2.2 hq
    obtain ⟨-, -, -, -, -, k2⟩ := step_data h1 h2.2
    refine ⟨z, q, h2.1, ?_, ?_, ?_, fun k d => ?_⟩
    · rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
    · rw [lw_len, sideLen_eq h2.1]
    · rw [lw_len, stp, after_eq h10, sideLen_eq k2]; exact_mod_cast k1
    · rw [rimB_eq h4, h5]; exact child_rel h3 hq _ _ _
  have C := cls Z.gen.env.set n
  refine (and_iff_right_of_imp fun K => ⟨both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨c', h4, h6, h5 ▸ h8⟩, ?_, fun _ => K⟩).2 ?_
  rotate_left
  · obtain ⟨τ, hτ, a⟩ := A.side s
    have hH : KK p ω h m n fun j => lw p ω h m n s (.beforeJump i) (.beforeJump i) j := .low cb cb
    have hN : KK p ω h m n fun j => rimLen (p.finite j ω) n' :=
      C.congr (C.addc (C.sub hH (.low (s := s) ca ca)) (-2)) (num.mono fun j ⟨z, q, _, k1, k2, k3, _⟩ => by simp only [lw] at k2 k3 ⊢; omega)
    have hu : KK p ω h m n fun j => P1647.start (lw p ω h m n s (.beforeJump i) (.beforeJump i) j) (rimLen (p.finite j ω) n') s := by
      cases s with
      | left => exact C.addc hH (-1)
      | right => exact C.sub hH hN
    have hρ : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
    refine ⟨τ * dir s, by rcases hτ with rfl | rfl <;> rcases hρ with h | h <;> simp [h], ((((a.move C hρ hτ hu).ge C (C.const 0)).lt C hN).mono fun y hy => old_up Z H hy).congr ?_⟩
    filter_upwards [num] with j ⟨z, q, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h1, h5, h2, h3]
  · obtain ⟨l, hl, hlim⟩ := rim_limit Z.gen.env.set.ready hn'
    cases s with
    | left =>
      refine hT.congr hP ⟨l / 4, by positivity, ?_⟩
      filter_upwards [num, above hP hl hlim 0] with j ⟨z, q, h1, h2, h3, h4, h5⟩ a k d hk hk'
      have := a k hk'
      rw [AtS.iff h1, h5, h3]
      have e : P1647.start (z.frame.sideList .left).length q .left + dir .left * k = (z.frame.sideList .left).length - 1 + -1 * k := by simp only [P1647.start, dir]
      rw [e]
      exact ⟨fun h => ⟨⟨h, hk⟩, by omega⟩, fun h => h.1.1⟩
    | right =>
      refine (hL (num.mono fun j ⟨z, q, h1, h2, h3, h4, h5⟩ => by omega)).congr hP ⟨l / 4, by positivity, ?_⟩
      filter_upwards [num, above hP hl hlim 0] with j ⟨z, q, h1, h2, h3, h4, h5⟩ a k d hk hk'
      have := a k hk'
      rw [AtS.iff h1, h5]
      have e : P1647.start (z.frame.sideList .right).length q .right + dir .right * k = lw p ω h m n .right (.afterJump i) (.afterJump i) j + 2 + 1 * k := by simp only [P1647.start, dir]; omega
      rw [e]
      exact ⟨fun h => ⟨⟨h, hk⟩, by omega⟩, fun h => h.1.1⟩


/-- The birth of a named child. -/
theorem born_of (E : Env p ω h m) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address) :
    ∃ i r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true ∧ (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s) ∧
      (∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e) ∧ (∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) (P873.child n s)).length) ∧
      ((∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) := by
  have T := typ_of E.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P865.OfKind true s) := by
    filter_upwards [hb, trace_pos E (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  refine ⟨i, r, hi, ha, hjmp, hb, born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩, (trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1, ?_⟩
  by_cases hk : P865.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- **A named child of the caller of a passage**, born at its end or later. -/
theorem kid_of (Z : Sure p ω h m) {i0 : ℕ} {t u : MosaicTime} (hi0 : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side) (hu : Plain u) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu' : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n u j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n u j = birthStep (p.finite j ω) n s) :
    RimC p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) (P873.child n s)  ∧
      Tap p.scale fun j k d => Rel (rimB (p.finite j ω) (P873.child n s)) (newLabels (p.finite j ω) (p.scale j) h m n t u s0) k d := by
  have hP := Z.gen.scale
  have E := Z.gen.env
  obtain ⟨i, r, hi, ha, hjmp, hb, born, hl, hk⟩ := born_of E hj h0 hf hu'
  have cb : IsCut h n (.beforeJump i) := .before hi ha hjmp
  have W := own_wn Z hi0
  have hn := own_here Z hi0
  have ho : (∀ᶠ j in atTop, stp p ω h m n u j < stp p ω h m n (.beforeJump i) j) ∨ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.beforeJump i) j :=
    ho.imp (fun h => by filter_upwards [h, hb] with j a b; rwa [b]) fun h => by filter_upwards [h, hb] with j a b; rwa [b]
  have hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j := ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le
  have lv := jump_live E hi ha hjmp
  have O := own_rel Z hi0 s0 lv hle .left
  refine child_of Z hi ha hjmp ((sweep_anch E hi0 s0).move E.set cb lv (fun s => E.tops n _ _ s W.lst cb) ho) ?_ (fun hs => own_land Z hi0 s0 hi ha hjmp hle hs 2 (.inl rfl)) born hl hk
  by_cases hs : F14.Side.left = s0
  swap
  · exact ⟨1, one_pos, .inl (O.mono fun j a k d _ _ h1 => hs ((a _ _).1 h1).1)⟩
  rcases ho with hlt | he
  · obtain ⟨δ, d0, h1⟩ := rise_plain Z hn W.lst cb trivial hlt .left
    refine ⟨δ / 2, half_pos d0, .inl ?_⟩
    filter_upwards [O, h1, (hP.const_mul_atTop (half_pos d0)).eventually_ge_atTop 1] with j a b c k d hk hk' h2
    have h3 := ((a _ _).1 h2).2.2.1
    have : ((k + 1 : ℤ) : ℝ) ≤ ((lw p ω h m n .left (.beforeJump i) (.beforeJump i) j - lw p ω h m n .left u (.beforeJump i) j : ℤ) : ℝ) := by push_cast at b ⊢; linarith
    have : k + 1 ≤ lw p ω h m n .left (.beforeJump i) (.beforeJump i) j - lw p ω h m n .left u (.beforeJump i) j := by exact_mod_cast this
    omega
  · obtain ⟨δ, d0, h1⟩ := rise_plain Z hn W.fst W.lst hu ((sweep_states E hi0).mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h) .left
    refine ⟨δ / 2, half_pos d0, .inr ⟨1, fun _ => 1, 0, .inl rfl, (tendsto_const_nhds (x := ((1 : ℤ) : ℝ))).div_atTop hP, ?_⟩⟩
    filter_upwards [O, h1, he, (hP.const_mul_atTop (half_pos d0)).eventually_ge_atTop 1] with j a b e c k d hk hk'
    have : ((k + 1 : ℤ) : ℝ) ≤ ((lw p ω h m n .left u u j - lw p ω h m n .left t u j : ℤ) : ℝ) := by push_cast at b ⊢; linarith
    have q1 : k + 1 ≤ lw p ω h m n .left u u j - lw p ω h m n .left t u j := by exact_mod_cast this
    have q2 : lw p ω h m n .left (.beforeJump i) (.beforeJump i) j = lw p ω h m n .left u u j := by rw [lw_len, lw_len, e]
    have q3 : lw p ω h m n .left u (.beforeJump i) j = lw p ω h m n .left u u j := by rw [lw_low, lw_low, e]
    rw [a, q2, q3]
    constructor
    · rintro ⟨-, -, -, h4⟩; rw [h4]; ring
    · intro h4; exact ⟨hs, by omega, by omega, by rw [h4]; ring⟩

/-- **A named child, from a base.** -/
theorem base_kid (Z : Sure p ω h m) {t₀ : MosaicTime} (B : Base p ω h m S n t₀) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ birthStep (p.finite j ω) n s) :
    RimC p ω h m S (P873.child n s) ∧ Tap p.scale fun j k d => Rel (rimB (p.finite j ω) (P873.child n s)) (S j) k d := by
  have hP := Z.gen.scale
  have E := Z.gen.env
  obtain ⟨i, r, hi, ha, hjmp, hb, born, hl, hk⟩ := born_of E hj h0 hf hu
  have cb : IsCut h n (.beforeJump i) := .before hi ha hjmp
  have hle : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ stp p ω h m n (.beforeJump i) j := by filter_upwards [ho, hb] with j a b; rwa [b]
  have hlt := B.early i cb hle
  have hn : Here p ω n := B.anch.live.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  refine child_of Z hi ha hjmp (B.anch.move E.set cb (jump_live E hi ha hjmp) (fun s => E.tops n _ _ s B.anch.cut cb) (.inl hlt)) ?_ (fun hs => B.at_jump Z hi ha hjmp hle hs 2 (.inl rfl)) born hl hk
  obtain ⟨δ, h2, h1⟩ := (rise_plain Z hn B.anch.cut cb trivial hlt .left).dry B.anch (jump_live E hi ha hjmp) hle
  refine ⟨δ / 2, half_pos h2, .inl ?_⟩
  filter_upwards [h1, jump_live E hi ha hjmp, (hP.const_mul_atTop (half_pos h2)).eventually_ge_atTop 1] with j a ⟨c, z, _, _, h3⟩ b k d hk hk' hR
  refine a (k + 1) d (by push_cast; linarith) ⟨z, h3, ?_⟩
  rw [AtS.iff h3, lw_len, sideLen_eq h3] at hR
  convert hR using 1; ring

/-- **The root of a rim**: the labels near it are one run or none, or the root has the number 0 only. -/
def Root (p : PrimaryData Ω) (ω : Ω) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop :=
  Tap p.scale (fun j k d => Rel (rimB (p.finite j ω) n) (S j) k d) ∨ ∀ᶠ j in atTop, ∀ d, Rel (rimB (p.finite j ω) n) (S j) 0 d → d = 0

/-- Roots of all callers below. -/
theorem root_down (Z : Sure p ω h m) (one : Once S) {b : S12.Address} (R : RimC p ω h m S b) (H : Root p ω S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under b r0.address) : Root p ω S r0.address := by
  rcases Relation.ReflTransGen.cases_tail hu with e | ⟨v, hv, s, e⟩
  · rw [e]; exact H
  · have hv' : Under (P873.child v s) r0.address := by rw [← e]; exact .refl
    rw [e]
    exact .inl (base_kid Z ((R.down Z one hv hj h0 hf (.head ⟨s, rfl⟩ hv')).base Z one) hj h0 hf hv' (.of_forall fun _ => Nat.zero_le _)).2

end CriticalFK.P2268
#print axioms CriticalFK.P2268.kid_of
#print axioms CriticalFK.P2268.root_down
