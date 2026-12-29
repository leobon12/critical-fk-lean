import CriticalFK.P2256Near

/-! P2256, part 5: the labels of a passage, seen from every caller on which a later piece works: `P2254.Mine`, `P2254.Rimmed` with the sharper ends of `P2256Step` and the comparison with the side X at the end of the passage of `P2256Near`.
The line of callers is that of `P2254Chain`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2256
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P1680 (Parent)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {X : ℕ → List ℕ}

/-- The labels on the two sides of `n` at the cut `t`. -/
structure Own (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (X : ℕ → List ℕ) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  mine : Mine p ω h m S n t
  arcs : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (QA p ω h m n s t) τ fun j k d => AtS p ω h m n t j fun z => Ext z.frame s (S j) k d
  one : ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → ∀ s k d, Ext z.frame s (S j) k d → 1 ≤ d
  tied : ∃ F, Bound p ω h m X n t F

/-- The labels on the rim of `n`. -/
structure Ringed (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (X : ℕ → List ℕ) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  rimmed : Rimmed p ω h m S n
  arcs : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (fun lo hi => ∃ n₁, Parent p ω h m n₁ n ∧ QB p ω h m n₁ n lo hi) τ
    fun j k d => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d
  one : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → ∀ k d, Rel c.disk.boundary (S j) k d → 1 ≤ d
  tied : ∃ F, Tied p ω h m X n F

theorem Ringed.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j) ∧ sideNumber d ∉ X j) : Ringed p ω h m X S n := by
  have key : ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → ∀ k d, ¬ Rel c.disk.boundary (S j) k d := by
    filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ c' h4 k d ⟨q, v, e, _, _, h5, h6⟩
    cases h1.symm.trans h4
    obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
    exact (h3 d' h7).1 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)
  refine ⟨.none (hl.mono fun j ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, fun d hd => (h3 d hd).1⟩), ⟨1, .inl rfl, .none (key.mono fun j hj k d ⟨c, h1, h2⟩ => hj c h1 k d h2)⟩,
    key.mono fun j hj c h1 k d h2 => (hj c h1 k d h2).elim, [], .none (hl.mono fun j ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, fun d hd => (h3 d hd).2⟩)⟩

variable (E : Gem p ω h m)
include E

/-- **Later cuts.** -/
theorem Own.move {t t' : MosaicTime} (A : Own p ω h m X S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) : Own p ω h m X S n t' := by
  have W : Wn p ω h m n t t' := ⟨A.mine.anch.cut, ht, ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le⟩
  have key : ∀ᶠ j in atTop, ∀ s k d, AtS p ω h m n t' j (fun z => Ext z.frame s (S j) k d) ↔ AtS p ω h m n t j (fun z => Ext z.frame s (S j) k d) ∧ k < lw p ω h m n s t t' j + 1 := by
    filter_upwards [A.mine.anch.live, hl, W.le, A.mine.anch.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6 s k d
    rw [AtS.iff h3, AtS.iff h4, ext_later h1 h2 h5 h3 h4 ((AtS.iff h3).1 h6)]
    rfl
  refine ⟨A.mine.move E.gen ht hl ho, fun s => ?_, ?_, ?_⟩
  · obtain ⟨τ, hτ, a⟩ := A.arcs s
    exact ⟨τ, hτ, (a.lt (w := fun j => lw p ω h m n s t t' j + 1) fun lo hi q => q.move E (live_here hl) W).congr (key.mono fun j hj k d => (hj s k d).symm)⟩
  · filter_upwards [key, A.one, A.mine.anch.live] with j k1 k2 ⟨c, y, _, _, h3⟩ z hz s k d hd
    exact k2 y h3 s k d ((AtS.iff h3).1 ((k1 s k d).1 ⟨z, hz, hd⟩).1)
  · obtain ⟨F, B⟩ := A.tied
    exact ⟨F, B.move hl W.le⟩

/-- **From the rim to the two sides at the start.** -/
theorem Ringed.anch (A : Ringed p ω h m X S n) : Own p ω h m X S n .start := by
  have hn : Here p ω n := A.rimmed.rim.here
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z := by
    filter_upwards [A.rimmed.rim.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, -⟩ := rim_of h1 h2
    exact ⟨c, z, h1, R.state, R⟩
  have some_iff : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {k d : ℤ}, mosaicCaller (p.finite j ω) n = some c →
      ((∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel c.disk.boundary (S j) k d) := by
    intro j c k d hc
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩
  refine ⟨A.rimmed.anch E.gen, fun s => ?_, ?_, ?_⟩
  · obtain ⟨τ, hτ, a⟩ := A.arcs
    cases s with
    | right =>
      have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => runs_trim (a.fwd (Q' := fun lo' hi' => ∃ lo hi n₁, Parent p ω h m n₁ n ∧ QB p ω h m n₁ n lo hi ∧ lo' = (fun j => max (lo j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) 0) ∧ hi' = fun j => min (hi j - (targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n)) (lw p ω h m n .right .start .start j + 1))
        (u := fun j => targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n) (v := fun _ => 0) (w := fun j => lw p ω h m n .right .start .start j + 1) fun lo hi ⟨n₁, H, q⟩ => ⟨lo, hi, n₁, H, q, rfl, rfl⟩)
        (Q' := QA p ω h m n .right .start) (by
          rintro _ _ ⟨lo, hi, n₁, H, q, rfl, rfl⟩
          rcases clear_or E.gen.scale (q.base.start E.gen H hε).1.len with k | k
          · exact .inl (k.mono fun j hj => by dsimp only at hj ⊢; omega)
          · exact .inr ((q.start E H hε).1 (k.mono fun j hj => by omega)))
      refine ⟨τ, hτ, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
      filter_upwards [both] with j ⟨c, z, h1, h2, R⟩ k d
      rw [AtS.iff h2, (ext_start R k d).1, some_iff h1, some_iff h1, lw_len, zero_mul, one_mul, sub_zero]
      rfl
    | left =>
      have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => runs_trim (a.bwd (Q' := fun lo' hi' => ∃ lo hi n₁, Parent p ω h m n₁ n ∧ QB p ω h m n₁ n lo hi ∧ lo' = (fun j => max (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - hi j + 1) 0) ∧ hi' = fun j => min (targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n - lo j + 1) (lw p ω h m n .left .start .start j + 1))
        (u := fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n) (v := fun _ => 0) (w := fun j => lw p ω h m n .left .start .start j + 1) fun lo hi ⟨n₁, H, q⟩ => ⟨lo, hi, n₁, H, q, rfl, rfl⟩)
        (Q' := QA p ω h m n .left .start) (by
          rintro _ _ ⟨lo, hi, n₁, H, q, rfl, rfl⟩
          rcases clear_or E.gen.scale (q.base.start E.gen H hε).2.len with k | k
          · exact .inl (k.mono fun j hj => by dsimp only at hj ⊢; omega)
          · exact .inr ((q.start E H hε).2 (k.mono fun j hj => by omega)))
      refine ⟨-τ, by omega, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
      filter_upwards [both] with j ⟨c, z, h1, h2, R⟩ k d
      rw [AtS.iff h2, (ext_start R k d).2, some_iff h1, some_iff h1, lw_len, zero_mul, one_mul, add_zero]
      rfl
  · filter_upwards [both, A.one] with j ⟨c, z, h1, h2, R⟩ k1 z' hz s k d hd
    cases h2.symm.trans hz
    cases s
    · rcases (ext_start R k d).2.1 hd with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact k1 c h1 _ _ h
    · rcases (ext_start R k d).1.1 hd with ⟨⟨h, -⟩, -⟩ | ⟨⟨h, -⟩, -⟩ <;> exact k1 c h1 _ _ h
  · obtain ⟨F, B⟩ := A.tied
    exact ⟨_, B.start E hn⟩

/-- A bridge changes the length of its side. -/
theorem turn_of {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, lw p ω h m n s (.beforeJump i) (.beforeJump i) j ≠ lw p ω h m n s (.afterJump i) (.afterJump i) j) : Turn p ω h m n s i :=
  ⟨.before hr ha hj, .after hr ha hj, (jump_facts E.gen.env hr ha hj).mono fun j ⟨_, _, _, _, _, k, _⟩ => after_eq k, hs⟩

/-- **From a caller to the rim of a child.** -/
theorem Own.child {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Own p ω h m X S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : Ringed p ω h m X S n' := by
  have R := A.mine.child E.gen hr ha hj hb hl hk
  obtain ⟨F, B⟩ := A.tied
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child ∧ OldBoundary (X j) z.disk ∧ OldBoundary (X j) e.child := by
    obtain ⟨δ, d0, nr⟩ := B.near
    filter_upwards [hb, hl, A.mine.anch.old, nr, E.gen.scale.eventually_gt_atTop 0] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5 h7 hP
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨_, z', -, -, h8, h9, -⟩ := h7 0 (by simpa using (mul_pos d0 hP).le)
    cases h1.1.symm.trans h8
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he, h9, oldBoundary_sub h9 hf he⟩
  have hd := born_designated E.gen.env.set.ready hb
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8, h7', h8'⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd => ⟨fun hm => ?_, fun hm => ?_⟩⟩
    · rw [h5] at hd
      exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
    · rw [h5] at hd
      exact face_child_new h3 h7' hs _ (old_mem h8' hm ⟨d, hd, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side E.gen.env.set hr ha hj (by
      filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h2
      exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
    have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
    have H : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
      filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h1.1
      exact ⟨z, e, s, k, h1, h3⟩⟩
    have cb : IsCut h n (.beforeJump i) := .before hr ha hj
    have ca : IsCut h n (.afterJump i) := .after hr ha hj
    have num : ∀ᶠ j in atTop, ∃ c z e c' q, mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧ IsPeelEvent (p.finite j ω).2.1 z e ∧ e.step = .bridge s q ∧
        mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧ q + 2 ≤ (z.frame.sideList s).length ∧
        rimLen (p.finite j ω) n' = q ∧ lw p ω h m n s (.beforeJump i) (.beforeJump i) j = (z.frame.sideList s).length ∧
        lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 + q = (z.frame.sideList s).length := by
      filter_upwards [both, hs, hd] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 h10
      obtain ⟨q, hq⟩ := h9 z e h2
      obtain ⟨-, k1, -⟩ := bridge_eats h1 (List.length_pos_of_mem (List.mem_of_getElem? h2.2)) h2.1 h2.2 hq
      obtain ⟨-, -, -, -, -, k2⟩ := step_data h1 h2.2
      refine ⟨c, z, e, c', q, h4, h5, h3, hq, h1, h2.1, by omega, ?_, ?_, ?_⟩
      · rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
      · rw [lw_len, sideLen_eq h2.1]
      · rw [lw_len, stp, after_eq h10, sideLen_eq k2]; exact_mod_cast k1
    have e : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s (.afterJump i) (.afterJump i) j - 2 :=
      num.mono fun j ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ => by omega
    have J : Turn p ω h m n s i := turn_of E hr ha hj (num.mono fun j ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ => by omega)
    -- the rim in places of the side
    have rel : ∀ᶠ j in atTop, ∀ k d, (∃ c, mosaicCaller (p.finite j ω) n' = some c ∧ Rel c.disk.boundary (S j) k d) ↔
        match s with
        | .left => (AtS p ω h m n (.beforeJump i) j (fun z => Ext z.frame .left (S j) (lw p ω h m n .left (.beforeJump i) (.beforeJump i) j - k) d) ∧ 0 ≤ k) ∧ k < rimLen (p.finite j ω) n'
        | .right => (AtS p ω h m n (.beforeJump i) j (fun z => Ext z.frame .right (S j) (lw p ω h m n .right (.beforeJump i) (.beforeJump i) j - rimLen (p.finite j ω) n' + 1 + k) d) ∧ 0 ≤ k) ∧ k < rimLen (p.finite j ω) n' := by
      filter_upwards [num] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ k d
      have := ext_child h3 h4 h7 (S j) k d
      have e0 : (∃ c, mosaicCaller (p.finite j ω) n' = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel e.child.boundary (S j) k d := by
        constructor
        · rintro ⟨c'', h11, h12⟩; cases h1.symm.trans h11; rwa [h2] at h12
        · exact fun h => ⟨c', h1, by rwa [h2]⟩
      rw [e0, this]
      cases s <;> dsimp only <;> rw [AtS.iff h6, h8, h9]
    refine ⟨R, ?_, ?_, F, B.child E J hn' H hb hl e⟩
    · obtain ⟨τ, hτ, a⟩ := A.arcs s
      have trim : ∀ {lo hi : ℕ → ℤ}, ((∀ᶠ j in atTop, hi j ≤ lo j) ∨ QB p ω h m n n' lo hi) → (∀ᶠ j in atTop, hi j ≤ lo j) ∨ ∃ n₁, Parent p ω h m n₁ n' ∧ QB p ω h m n₁ n' lo hi := fun h => h.imp id fun h => ⟨n, H, h⟩
      cases s with
      | left => exact ⟨-τ, by omega, (runs_trim (a.bwd (v := fun _ => 0) fun lo hi q => trim (q.child E hn' H cb ca e).1) fun _ _ h => h).congr (rel.mono fun j hj k d => (hj k d).symm)⟩
      | right => exact ⟨τ, hτ, (runs_trim (a.fwd (v := fun _ => 0) fun lo hi q => trim (q.child E hn' H cb ca e).2) fun _ _ h => h).congr (rel.mono fun j hj k d => (hj k d).symm)⟩
    · filter_upwards [rel, A.one] with j k1 k2 c hc k d hd
      have := (k1 k d).1 ⟨c, hc, hd⟩
      cases s
      · obtain ⟨⟨⟨z, hz, h⟩, -⟩, -⟩ := this; exact k2 z hz _ _ _ h
      · obtain ⟨⟨⟨z, hz, h⟩, -⟩, -⟩ := this; exact k2 z hz _ _ _ h

end CriticalFK.P2256
