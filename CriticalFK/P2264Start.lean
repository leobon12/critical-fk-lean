import CriticalFK.P2264Base

/-! P2264, part 6: a rim whose arcs have old ends (`RimC`) gives a `Base` at the start (`RimC.base`) and the list of the left side at the start (`RimC.point`); a `Base` gives the rim of every
later child (`Base.child`, `Base.kid`), hence all callers below (`RimC.down`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2264
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647 P1648 P1680 P2254
open P873 (IsCentral)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

theorem req_of (Z : Sure p ω h m) {i : ℕ} (ht : IsCut h n (.beforeJump i) ∨ IsCut h n (.afterJump i)) :
    ∃ r, (mosaicRequests h)[i]? = some r ∧ r.address = n ∧ r.isJump = true := by
  rcases ht with ht | ht <;> obtain ⟨j, hv⟩ := (cut_valid (Z.gen.env.adm.mono fun j hj => hj.2.1) ht).exists <;> exact designated_request (hv.2.2 i (by simp))

theorem lim (Z : Sure p ω h m) {y : ℕ → ℤ} (hy : KK p ω h m n y) : ∃ c : ℝ, Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 c) := (Z.gen.env.set.tame n y hy).limit Z.gen.scale

/-- A number of the order of the scale exceeds small ones. -/
theorem above {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {l : ℝ} (hl : 0 < l) (hy : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 l)) (a : ℤ) :
    ∀ᶠ j in atTop, ∀ k : ℤ, (k : ℝ) ≤ l / 4 * P j → k + a < y j := by
  filter_upwards [hy.eventually (lt_mem_nhds (half_lt_self hl)), hP.eventually_gt_atTop 0, (hP.const_mul_atTop (show 0 < l / 4 by positivity)).eventually_gt_atTop (a : ℝ)] with j h1 h2 h3 k hk
  have := (lt_div_iff₀ h2).1 h1
  have : ((k + a : ℤ) : ℝ) < y j := by push_cast; linarith
  exact_mod_cast this

theorem pos_dir (T : ℤ) (s : F14.Side) (k : ℤ) : pos T s k = T + dir s * (1 + k) := by cases s <;> simp only [pos, dir] <;> ring

section start
variable (Z : Sure p ω h m) (one : Once S) (A : RimC p ω h m S n)
include Z A

omit Z in
theorem RimC.first : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧
    Rim (p.finite j ω) n (rimB (p.finite j ω) n) z ∧ ∀ q d, Rel (rimB (p.finite j ω) n) (S j) q d → 0 ≤ q ∧ q < rimLen (p.finite j ω) n := by
  filter_upwards [A.live] with j ⟨c, h1, h2, h3⟩
  obtain ⟨z, R, -⟩ := rim_of h1 h2
  rw [← rimB_eq h1] at R
  refine ⟨c, z, h1, h2, R.state, R, fun q d hq => ?_⟩
  obtain ⟨q', rfl, h4⟩ := hq.nat
  have := R.len
  omega

include one

theorem RimC.firm {i : ℕ} {s : F14.Side} (hb : IsCut h n (.beforeJump i)) (hc : IsCut h n (.afterJump i))
    (hs : ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j < lw p ω h m n s (.beforeJump i) (.beforeJump i) j) (c : ℤ) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1) :
    Tap p.scale fun j k d => AtS p ω h m n .start j fun z => Rel (z.frame.sideList s) (S j) (lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k) d := by
  have hP := Z.gen.scale
  have hn := A.here
  have C := old_cls Z n
  have D := cls Z.gen.env.set n
  have hd : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
  have hσ : dir s * ρ = 1 ∨ dir s * ρ = -1 := by rcases hd with h | h <;> rcases hρ with rfl | rfl <;> simp [h]
  obtain ⟨τ, hτ, a⟩ := A.rim
  have kN := old_rim Z hn
  have mv : ∀ u, Old p ω h m n u → Arcs3 (Old p ω h m n) τ fun j k d => Rel (rimB (p.finite j ω) n) (S j) (u j + 1 * k) d := fun u hu => by
    have := a.move C (.inl rfl) hτ hu
    rwa [mul_one] at this
  obtain ⟨L, hL, hR⟩ := a.or ((mv _ kN).or (mv _ kN.neg))
  have kT : KK p ω h m n fun j => targetAt (p.finite j ω) n := seen_target Z.gen.env.set hn
  have kX : KK p ω h m n fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j := .low hc hc
  have W : Wn p ω h m n (.afterJump i) (.afterJump i) := .one hc
  obtain ⟨a₀, h0, hland⟩ := Z.way.land n .start .start s i hn (.one .start) hb (.of_forall fun _ => Nat.zero_le _) (hs.mono fun j hj => hj.ne)
  have kY : KK p ω h m n fun j => targetAt (p.finite j ω) n + dir s * (1 + (lw p ω h m n s (.afterJump i) (.afterJump i) j + c)) :=
    (kT.add ((kX.addc (1 + c)).zsmul (dir s))).congr (.of_forall fun j => by ring)
  have off : ∀ y, Old p ω h m n y → ∃ e : ℝ, e ≠ 0 ∧ Tendsto (fun j => ((y j - (targetAt (p.finite j ω) n + dir s * (1 + (lw p ω h m n s (.afterJump i) (.afterJump i) j + c))) : ℤ) : ℝ) / p.scale j) atTop (𝓝 e) := fun y hy => by
    refine far Z (hy.1.sub kY) fun ⟨e, he⟩ => ?_
    have key : ∀ᶠ j in atTop, lw p ω h m n s (.afterJump i) (.afterJump i) j = lw p ω h m n s .start .start j := by
      rcases hd with h1 | h1
      · exact low_far Z hn hy W 1 ⟨-e - 1 - c, he.mono fun j hj => by dsimp only at hj; rw [h1] at hj; linarith⟩
      · exact low_far Z hn hy.neg W (-1) ⟨e - 1 - c, he.mono fun j hj => by dsimp only at hj; rw [h1] at hj; linarith⟩
    refine h0 (tendsto_nhds_unique hland ((tendsto_const_nhds (x := (0 : ℝ))).congr' (key.mono fun j hj => ?_)))
    dsimp only; rw [hj]; simp
  have T := tap_arcs hP hτ hσ (lim Z kY) (L := L) (R := fun j q d => Rel (rimB (p.finite j ω) n) (S j) q d ∨ Rel (rimB (p.finite j ω) n) (S j) (rimLen (p.finite j ω) n + 1 * q) d ∨
      Rel (rimB (p.finite j ω) n) (S j) (- rimLen (p.finite j ω) n + 1 * q) d) (fun a ha => ⟨off _ (hL a ha).1, off _ (hL a ha).2.1, lim Z (hL a ha).2.2.1⟩) hR (by
    filter_upwards [A.first, one.rel] with j ⟨_, _, _, _, _, _, hr⟩ h1 q d d' a b
    rcases a with a | a | a <;> rcases b with b | b | b <;> first
      | exact h1 _ _ _ _ a b
      | (exfalso; have := hr _ _ a; have := hr _ _ b; omega))
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : ℕ → ℤ → ℤ → Prop, ∀ j q d, R₂ j q d ↔ (Rel (rimB (p.finite j ω) n) (S j) (pos (targetAt (p.finite j ω) n) s q) d ∨
      Rel (rimB (p.finite j ω) n) (S j) (pos (targetAt (p.finite j ω) n) s q + rimLen (p.finite j ω) n) d ∨ Rel (rimB (p.finite j ω) n) (S j) (pos (targetAt (p.finite j ω) n) s q - rimLen (p.finite j ω) n) d) :=
    ⟨_, fun _ _ _ => Iff.rfl⟩
  have T' : Tap p.scale fun j k d => R₂ j ((lw p ω h m n s (.afterJump i) (.afterJump i) j + c) + ρ * k) d := by
    refine T.congr hP ⟨1, one_pos, .of_forall fun j k d _ _ => ?_⟩
    dsimp only
    have e : targetAt (p.finite j ω) n + dir s * (1 + (lw p ω h m n s (.afterJump i) (.afterJump i) j + c)) + dir s * ρ * k = pos (targetAt (p.finite j ω) n) s (lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k) := by
      rw [pos_dir]; ring
    rw [hR₂, e, show ∀ q N : ℤ, N + 1 * q = q + N from fun _ _ => by ring, show ∀ q N : ℤ, -N + 1 * q = q - N from fun _ _ => by ring]
  have T₂ := T'.cut hP (R := R₂) (X := fun j => lw p ω h m n s (.afterJump i) (.afterJump i) j + c) hρ (M := lw p ω h m n s .start .start) ⟨-a₀, neg_ne_zero.2 h0, by
    have h2 := hland.neg.sub ((tendsto_const_nhds (x := (c : ℝ))).div_atTop hP)
    rw [sub_zero] at h2
    exact h2.congr fun j => by push_cast; ring⟩
  obtain ⟨l, hl, hlim⟩ := Z.gen.pos n s _ _ hn W
  refine T₂.congr hP ⟨l / 4, by positivity, ?_⟩
  filter_upwards [A.first, above hP hl hlim (-c)] with j ⟨_, z, _, _, h3, R, _⟩ h5 k d hk hk'
  have := h5 k hk'
  rw [AtS.iff h3, R.start_side, lw_len (t := .start), hR₂]
  have h6 : 0 ≤ lw p ω h m n s (.afterJump i) (.afterJump i) j + c + ρ * k := by rcases hρ with rfl | rfl <;> omega
  exact ⟨fun h => ⟨⟨h.1, h6⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- **The start of a caller is a base.** -/
theorem RimC.base : Base p ω h m S n .start := by
  refine ⟨A.ok.anch Z.gen.env.set, fun i hb _ => ?_, fun i s hb hc _ hs c ρ hρ => A.firm Z one hb hc hs c hρ⟩
  obtain ⟨r, hi, ha, hj⟩ := req_of Z (.inl hb)
  exact P2261.jump_pos Z.gen.env hi ha hj

/-- **The left list at the start.** -/
theorem RimC.left : Tap p.scale (SlotAt p ω h m S n .start .left) := by
  have hP := Z.gen.scale
  have hn := A.here
  obtain ⟨l, hl, hlim⟩ := Z.gen.pos n .left .start .start hn (.one .start)
  have T : Tap p.scale (fun j k d => Rel (rimB (p.finite j ω) n) (S j) (sourceAt (p.finite j ω) n + 1 * k) d) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ k : ℤ, 0 ≤ k → (k : ℝ) ≤ δ * p.scale j → sourceAt (p.finite j ω) n + k < rimLen (p.finite j ω) n := by
    by_cases h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0
    · obtain ⟨l', hl', hlim'⟩ := rim_limit Z.gen.env.set.ready hn
      refine ⟨(A.root h0).congr hP ⟨1, one_pos, h0.mono fun j hj k d _ _ => by dsimp only; rw [hj, zero_add, one_mul]⟩, l' / 4, by positivity, ?_⟩
      filter_upwards [h0, above hP hl' hlim' 0] with j a b k _ hk
      have := b k hk; omega
    · have off : ∀ y, Old p ω h m n y → ∃ e : ℝ, e ≠ 0 ∧ Tendsto (fun j => ((y j - sourceAt (p.finite j ω) n : ℤ) : ℝ) / p.scale j) atTop (𝓝 e) := fun y hy => by
        refine far Z (hy.1.sub (.source n)) fun ⟨e, he⟩ => h0 (src_far Z hn hy ⟨-e, he.mono fun j hj => by dsimp only at hj ⊢; omega⟩)
      obtain ⟨τ, hτ, L, hL, hR⟩ := A.rim
      refine ⟨tap_arcs hP hτ (.inl rfl) (lim Z (.source n)) (L := L) (R := fun j q d => Rel (rimB (p.finite j ω) n) (S j) q d)
        (fun a ha => ⟨off _ (hL a ha).1, off _ (hL a ha).2.1, lim Z (hL a ha).2.2.1⟩) hR (one.rel.mono fun j h1 q d d' a b => h1 _ _ _ _ a b), ?_⟩
      obtain ⟨δ, k1, k2 | k2⟩ := end_side hP (off _ (old_rim Z hn))
      · obtain ⟨j, a, ⟨_, _, _, _, _, R, _⟩, b⟩ := (k2.and ((A.first).and (hP.eventually_ge_atTop 0))).exists
        have := a 0 (by simpa using mul_nonneg k1.le b)
        have := R.source.2.1
        omega
      · refine ⟨δ, k1, k2.mono fun j hj k hk hk' => hj k ?_⟩
        rwa [abs_of_nonneg (by exact_mod_cast hk)]
  obtain ⟨T, δ, hδ, hr⟩ := T
  refine T.congr hP ⟨min δ (l / 4), lt_min hδ (by positivity), ?_⟩
  filter_upwards [A.first, hr, above hP hl hlim 0, hP.eventually_ge_atTop 0] with j ⟨_, z, _, _, h3, R, rg⟩ h4 h5 h6 k d hk hk'
  have h7 := h4 k hk (hk'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) h6))
  have h8 := h5 k (hk'.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) h6))
  rw [lw_len] at h8
  change k + 0 < ((sideLen (p.finite j ω) n 0 .left : ℕ) : ℤ) at h8
  have h9 := R.source.1
  unfold SlotAt
  rw [AtS.iff h3, R.start_active, R.start_side, ← sideLen_eq R.state]
  rcases hk.eq_or_lt with rfl | hk
  · simp
  · have e : ∀ q, Rel (rimB (p.finite j ω) n) (S j) q d → 0 ≤ q ∧ q < rimLen (p.finite j ω) n := fun q => rg q d
    simp only [pos]
    constructor
    · intro H
      refine .inr ⟨by omega, ⟨?_, by omega⟩, by omega⟩
      rcases R.tgt with ht | ht
      · exact .inl (by convert H using 1; omega)
      · exact .inr (.inl (by convert H using 1; omega))
    · rintro (⟨h, _⟩ | ⟨_, ⟨H, _⟩, _⟩)
      · omega
      rcases H with H | H | H
      all_goals
        have := e _ H
        convert H using 1
        rcases R.tgt with ht | ht <;> omega
end start

/-- No label on the rim. -/
theorem RimC.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ Set.range c.disk.dart, sideNumber d ∉ Lb (S j)) : RimC p ω h m S n := by
  have key : ∀ᶠ j in atTop, ∀ k d, ¬ Rel (rimB (p.finite j ω) n) (S j) k d := by
    filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d ⟨q, v, e, _, _, h5, h6⟩
    rw [rimB_eq h1] at h5
    obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
    exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)
  exact ⟨(RimOK.none (h := h) (m := m) hl).live, ⟨1, .inl rfl, .none key⟩, fun _ => ⟨1, one_pos, .inl (key.mono fun j hj k d _ _ => hj k d)⟩⟩

/-- **The rim of a child** which is born later. -/
theorem Base.child (Z : Sure p ω h m) {t₀ : MosaicTime} (B : Base p ω h m S n t₀) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hle : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ stp p ω h m n (.beforeJump i) j) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : RimC p ω h m S n' := by
  have hP := Z.gen.scale
  have cb : IsCut h n (.beforeJump i) := .before hi ha hj
  have ca : IsCut h n (.afterJump i) := .after hi ha hj
  have hlt := B.early i cb hle
  have hn : Here p ω n := B.anch.live.mono fun j ⟨c, _, h, _⟩ => ⟨c, h⟩
  have A := B.anch.move Z.gen.env.set cb (jump_live Z.gen.env hi ha hj) (fun s => Z.gen.env.tops n _ _ s B.anch.cut cb) (.inl hlt)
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
  · refine .none ?_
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
  refine ⟨both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨c', h4, h6, h5 ▸ h8⟩, ?_, fun _ => ?_⟩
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
      obtain ⟨δ, h0, h1⟩ := (rise_plain Z hn B.anch.cut cb trivial hlt .left).dry B.anch (jump_live Z.gen.env hi ha hj) hle
      refine ⟨δ / 2, half_pos h0, .inl ?_⟩
      filter_upwards [h1, num, (hP.const_mul_atTop (half_pos h0)).eventually_ge_atTop 1] with j a ⟨z, q, h1, h2, h3, h4, h5⟩ b k d hk hk' hR
      refine a (k + 1) d (by push_cast; linarith) ⟨z, h1, ?_⟩
      have := ((h5 k d).1 hR).1.1
      simp only [P1647.start, dir] at this
      convert this using 1; ring
    | right =>
      refine (B.at_jump Z hi ha hj hle (s := .right) (num.mono fun j ⟨z, q, h1, h2, h3, h4, h5⟩ => by omega) 2 (.inl rfl)).congr hP ⟨l / 4, by positivity, ?_⟩
      filter_upwards [num, above hP hl hlim 0] with j ⟨z, q, h1, h2, h3, h4, h5⟩ a k d hk hk'
      have := a k hk'
      rw [AtS.iff h1, h5]
      have e : P1647.start (z.frame.sideList .right).length q .right + dir .right * k = lw p ω h m n .right (.afterJump i) (.afterJump i) j + 2 + 1 * k := by simp only [P1647.start, dir]; omega
      rw [e]
      exact ⟨fun h => ⟨⟨h, hk⟩, by omega⟩, fun h => h.1.1⟩

/-- **The rim of a named child** which is born later. -/
theorem Base.kid (Z : Sure p ω h m) {t₀ : MosaicTime} (B : Base p ω h m S n t₀) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : ∀ᶠ j in atTop, stp p ω h m n t₀ j ≤ birthStep (p.finite j ω) n s) : RimC p ω h m S (P873.child n s) := by
  have E := Z.gen.env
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
  refine B.child Z hi ha hjmp (by filter_upwards [ho, hb] with j a b; rwa [b]) (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : P865.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem RimC.down (Z : Sure p ω h m) (one : Once S) {b : S12.Address} (hu : Under b n') (A : RimC p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : RimC p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    exact ((ih (.head ⟨s, rfl⟩ hr)).base Z one).kid Z hj h0 hf hr (.of_forall fun _ => Nat.zero_le _)

end CriticalFK.P2264
