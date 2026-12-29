import CriticalFK.P2269Seen
import CriticalFK.P2266Far
import CriticalFK.P2269Eat

/-! P2269, part 4: the slot which a bridge pairs, among the labels which a passage or a ring made BEFORE at the same caller, has no constant number (`same_sweep`, `same_ring`); with `rim_land`: it is no label, or its number has the
order of the scale (`paired`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2269
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2264
open P1648 (Eater ringTimes ring_times ring_side ring_state)
open P873 (IsCentral)
open P2254 (lw Wn Clear lows_clear K0)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-! ### Arcs at one height -/

/-- **The number at one height** is settled: none, or one reading. -/
theorem arcs_value {K : (ℕ → ℤ) → Prop} (C : Cls K) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) {R : ℕ → ℤ → ℤ → Prop} (A : Arcs3 K τ R) {u : ℕ → ℤ} (hu : K u)
    (one : ∀ᶠ j in atTop, ∀ d d', R j (u j) d → R j (u j) d' → d = d') :
    (∀ᶠ j in atTop, ∀ d, ¬ R j (u j) d) ∨ ∃ y, K y ∧ ∀ᶠ j in atTop, ∀ d, R j (u j) d ↔ d = y j := by
  obtain ⟨L, h1, h2⟩ := A
  have dich : ∀ a ∈ L, (∀ᶠ j in atTop, a.1 j ≤ u j ∧ u j < a.2.1 j) ∨ ∀ᶠ j in atTop, ¬ (a.1 j ≤ u j ∧ u j < a.2.1 j) := fun a ha => by
    obtain ⟨k1, k2, -⟩ := h1 a ha
    rcases C.le k1 hu with h3 | h3
    · rcases C.le k2 hu with h4 | h4
      · exact .inr (h4.mono fun j hj => by omega)
      · exact .inl (by filter_upwards [h3, h4] with j a b; exact ⟨a, b⟩)
    · exact .inr (h3.mono fun j hj => by omega)
  by_cases h0 : ∃ a ∈ L, ∀ᶠ j in atTop, a.1 j ≤ u j ∧ u j < a.2.1 j
  · obtain ⟨a, ha, h3⟩ := h0
    refine .inr ⟨fun j => a.2.2 j + τ * u j, C.add (h1 a ha).2.2 (C.sgn hu hτ), ?_⟩
    filter_upwards [h2, h3, one] with j h4 h5 h6 d
    have h7 : R j (u j) (a.2.2 j + τ * u j) := (h4 _ _).2 ⟨a, ha, h5.1, h5.2, rfl⟩
    exact ⟨fun h => h6 _ _ h h7, fun h => h ▸ h7⟩
  · have h3 : ∀ᶠ j in atTop, ∀ a ∈ L.toFinset, ¬ (a.1 j ≤ u j ∧ u j < a.2.1 j) :=
      (Finset.eventually_all _).2 fun a ha => (dich a (List.mem_toFinset.1 ha)).resolve_left fun h => h0 ⟨a, List.mem_toFinset.1 ha, h⟩
    refine .inl ?_
    filter_upwards [h2, h3] with j h4 h5 d hd
    obtain ⟨a, ha, h6, h7, -⟩ := (h4 _ _).1 hd
    exact h5 a (List.mem_toFinset.2 ha) ⟨h6, h7⟩

theorem zero_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {y : ℕ → ℤ} {c : ℤ} (h : ∀ᶠ j in atTop, y j = c) {l : ℝ} (hl : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 l)) : l = 0 :=
  tendsto_nhds_unique hl (fixed_limit hP ⟨c, h⟩)

/-! ### The same caller -/

section same
variable (Z : Sure p ω h m) {i : ℕ} (hn : Here p ω n) (ha : IsCut h n (.afterJump i))
include Z hn ha

/-- The labels of a passage. -/
theorem same_sweep {t u : MosaicTime} (hu : IsCut h n u) {s0 s : F14.Side} {c0 : ℤ}
    (st : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j)
    (hle : ∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i) j)
    (hr : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧
      Rel (z.frame.sideList s) (newLabels (p.finite j ω) (p.scale j) h m n t u s0) (lw p ω h m n s (.afterJump i) (.afterJump i) j + 1) c0) : False := by
  have key : ∀ᶠ j in atTop, lw p ω h m n s u u j - lw p ω h m n s (.afterJump i) (.afterJump i) j = c0 + 1 ∧ 0 < c0 + 1 := by
    filter_upwards [hr, st, hle] with j ⟨y, h1, h2⟩ ⟨c, z, w, h3, h4, h5, h6, h7⟩ h8
    obtain ⟨g1, g2, -⟩ := sweep_side h3 h4 h7.le h5 h6 s0 (newLabels_eq h5 h6)
    have h9 := ((side_later h3 h4 h8 h6 h1 g1 s _ _).1 h2).1
    obtain ⟨rfl, -, h10, h11⟩ := (g2 _ _ _).1 h9
    rw [P2263.lw_len (t := u)]
    omega
  rcases lows_clear (s := s) Z.gen hn (.one hu) (.one ha) with h1 | ⟨c, hc, h1⟩
  · obtain ⟨j, h2, h3⟩ := (h1.and key).exists; dsimp only at h2; omega
  · exact hc.ne' (zero_lim Z.gen.scale (key.mono fun j h => h.1) h1)

omit ha in
/-- **A cut of a ring near a reading is an end of the ring.** -/
theorem cut_end {i0 : ℕ} {t : MosaicTime} (hc : RingCut h i0 n t) {N : ℕ → ℕ}
    (hN : ∀ᶠ j in atTop, ∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m n i0 z e ∧ e.step = .face s runs ∧ N j = runs.length) {y : ℕ → ℤ} (hy : K0 p ω h m n y)
    (h0 : Fixed fun j => y j - (⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ)) :
    (∀ᶠ j in atTop, ⌊(N j : ℝ) * mosaicTime m t⌋₊ = 0) ∨ ∀ᶠ j in atTop, ⌊(N j : ℝ) * mosaicTime m t⌋₊ = N j := by
  rcases ring_ends Z.gen.env.set.legal hc with rfl | rfl | ⟨ε, a, b, hr, hab, hneu⟩
  · exact .inl (.of_forall fun j => by simp [mosaicTime])
  · exact .inr (.of_forall fun j => by simp [mosaicTime])
  · left
    have hL : P1681.Legit p ω h n (-1, false, i0, t) :=
      ⟨⟨_, hr, .inr ⟨n, ε, a, b, rfl⟩, by simpa [MosaicRequest.times] using hab⟩, hneu, .outside Z.gen.site.ready hr hn⟩
    have e : ∀ᶠ j in atTop, P1681.numSum (p.finite j ω) (p.scale j) h m [(-1, false, i0, t)] = -(⌊(N j : ℝ) * mosaicTime m t⌋₊ : ℤ) := by
      filter_upwards [hN] with j ⟨z, e, s, runs, h1, h2, h3⟩
      simp [P1681.numSum, P1681.ringNum, P1681.ringLen_chunk hr h1 h2, h3]
    have := marks_off Z.ring hy _ [(-1, false, i0, t)] le_rfl (by simpa using hL) (by
      obtain ⟨c, hc⟩ := h0
      exact ⟨c, by filter_upwards [hc, e] with j a b; rw [b, ← a]; ring⟩)
    filter_upwards [this, e] with j a b
    omega

/-- The labels on the outer side of a slice. -/
theorem same_ring {i0 : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i0]? = some r) (hr : isRing r = true) (hrn : r.address = n) (hb : IsCut h n (.beforeJump i)) {s : F14.Side} {c0 : ℤ}
    (hle : ∀ᶠ j in atTop, stp p ω h m n (.afterJump i0) j ≤ stp p ω h m n (.beforeJump i) j)
    (hz : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some z ∧
      Rel (z.frame.sideList s) (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0)) (lw p ω h m n s (.afterJump i) (.afterJump i) j + 1) c0) : False := by
  subst hrn
  have E := Z.gen.env
  have hj := (P865.ring_jump hr).1
  obtain ⟨s0, hs⟩ := ring_side E hi hr
  obtain ⟨c1, c2, hcut⟩ := ring_times (m := m) hi hr
  have ca : IsCut h r.address (.afterJump i0) := .after hi rfl hj
  have cb : IsCut h r.address (.beforeJump i0) := .before hi rfl hj
  set a := lw p ω h m r.address s (.afterJump i) (.afterJump i) with haa
  set L1 := lw p ω h m r.address s (.afterJump i0) (.afterJump i0) with hL1
  set L0 := lw p ω h m r.address s (.beforeJump i0) (.beforeJump i0) with hL0
  have G : ∀ᶠ j in atTop, ∃ N : ℕ, (∃ z e s runs, jumpAt (p.finite j ω) (p.scale j) h m r.address i0 z e ∧ e.step = .face s runs ∧ N = runs.length) ∧ s = s0 ∧ L1 j + 2 = L0 j + N ∧ a j + 1 < L1 j ∧
      a j < lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j ∧ stp p ω h m r.address (.beforeJump i0) j ≤ stp p ω h m r.address (.beforeJump i) j ∧
      ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ < ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ ≤ N ∧
      c0 = if s0 = .left then L1 j - a j - ⌊(N : ℝ) * mosaicTime m (ringTimes r).1⌋₊ else ⌊(N : ℝ) * mosaicTime m (ringTimes r).2⌋₊ - L1 j + a j := by
    filter_upwards [hz, hle, ring_state E hi hr, hs, E.set.legal.at hi] with j ⟨y, h1, h2⟩ h3 ⟨c, z, e, s1, runs, k1, k2, k3, k4, k5, k6, k7, k8⟩ h4 hv
    obtain ⟨runs', h5⟩ := h4 z e k3
    cases k7.symm.trans h5
    have hw := valid_state k1 k2 k5
    obtain ⟨-, f1, -⟩ := face_eats k1 k2 k3.1 k3.2 k7 (by omega)
    have g1 : mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i0) j) = some z := k3.1
    obtain ⟨-, g2, -⟩ := sweep_side k1 k2 (by omega) g1 k5 s0 rfl
    have hsn := fun v d => P2266.slice_num (m := m) hi hr hv k1 k2 k3 k7 (by omega) hw k4 (S := (sideLabels e.after.frame s0).filter fun a => a.1 ∉ z.disk.boundary) rfl rfl rfl rfl v d
    rw [hcut] at hsn
    dsimp only at hsn
    have old : OldBoundary (Lb (chartInterface (p.finite j ω) (p.scale j) h m (i0, true, 0))) e.after.disk :=
      oldBoundary_of_subset hw.1 fun v hv' => ((P1648.outer_one hi hr hv k1 k2 k3 k7 (by omega) hw k4).2.2.2.2.2 v hv').1
    have h6 := ((side_later k1 k2 h3 k5 h1 old s _ _).1 h2).1
    obtain ⟨q, v, d, q1, q2, q3, q4⟩ := id h6
    obtain ⟨n1, n2, n3, -⟩ := hsn v c0
    obtain ⟨d0, q5, q6, q7, q8⟩ := n3.1 ⟨d, q2, q4⟩
    obtain ⟨d1, q9, q10⟩ := q5
    obtain ⟨rfl, -, q11, q12⟩ := (g2 s _ d0).1 ⟨q, v, d1, q1, q9, q3, q10⟩
    have b1 : L1 j = (e.after.frame.sideList s).length := by rw [hL1, P2263.lw_len, sideLen_eq k5]
    have b0 : L0 j = (z.frame.sideList s).length := by rw [hL0, P2263.lw_len, sideLen_eq g1]
    have b2 : lw p ω h m r.address s (.beforeJump i) (.beforeJump i) j = (y.frame.sideList s).length := by rw [P2263.lw_len, sideLen_eq h1]
    rw [sideLen_eq k5] at q11 q12
    obtain ⟨x, hx1, hx2⟩ := h2.nat
    refine ⟨runs.length, ⟨z, e, _, runs, k3, k7, rfl⟩, rfl, by omega, by omega, by omega, by omega, by omega, n2, ?_⟩
    rw [q8]
    split_ifs <;> omega
  obtain ⟨N, G⟩ := G.choice
  have hNj := G.mono fun j h => h.1
  have hs0 : s = s0 := by obtain ⟨j, h⟩ := G.exists; exact h.2.1
  have hy : K0 p ω h m r.address fun j => L1 j - a j := (Seen.low ca ca).sub (.low ha ha)
  have C1 := lows_clear (s := s) Z.gen hn (.one ca) (.one ha)
  by_cases h0 : s0 = .left
  · simp only [h0, ite_true] at G
    rcases cut_end Z hn c1 hNj hy ⟨c0, G.mono fun j h => h.2.2.2.2.2.2.2.2.symm⟩ with h1 | h1
    · have h2 : ∀ᶠ j in atTop, L1 j - a j = c0 := by filter_upwards [G, h1] with j ⟨_, _, _, _, _, _, _, _, g⟩ h; rw [g, h]; simp
      rcases C1 with h3 | ⟨c, hc, h3⟩
      · obtain ⟨j, h4, _, _, _, h5, _⟩ := (h3.and G).exists
        change L1 j - a j ≤ 0 at h4; omega
      · exact hc.ne' (zero_lim Z.gen.scale h2 h3)
    · obtain ⟨j, h4, _, _, _, _, _, _, h5, h6, _⟩ := (h1.and G).exists
      omega
  · simp only [h0, ite_false] at G
    rcases cut_end Z hn c2 hNj hy ⟨-c0, G.mono fun j h => by have := h.2.2.2.2.2.2.2.2; dsimp only; omega⟩ with h1 | h1
    · obtain ⟨j, h4, _, _, _, _, _, _, h5, h6, _⟩ := (h1.and G).exists
      omega
    · obtain ⟨c, hc, h2⟩ := Z.way.land r.address (.beforeJump i0) (.beforeJump i0) s i hn (.one cb) hb (G.mono fun j h => h.2.2.2.2.2.1) (G.mono fun j h => h.2.2.2.2.1.ne)
      refine hc (zero_lim Z.gen.scale (c := c0 - 2) ?_ h2)
      filter_upwards [G, h1] with j ⟨_, _, g1, _, _, _, _, _, g⟩ h
      rw [h] at g
      change a j - L0 j = c0 - 2; omega
end same

/-! ### The paired slot -/

/-- **The paired slot is no label, or its number has the order of the scale.** -/
theorem paired (Z : Sure p ω h m) {i' : ℕ} {r' : MosaicRequest} (W : Eater p ω h m i' r' (.beforeJump i')) (hj' : r'.isJump = true) {u : MosaicTime}
    (one : ∀ᶠ j in atTop, P1647.One (S j)) (K : Spot p ω h m S n u r'.address (.beforeJump i')) (A : r'.address = n → Anch p ω h m S n u)
    (same : r'.address = n → (∀ᶠ j in atTop, stp p ω h m n u j ≤ stp p ω h m n (.beforeJump i') j) → ∀ s c0, ¬ ∀ᶠ j in atTop, ∃ z,
      mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i') j) = some z ∧ Rel (z.frame.sideList s) (S j) (lw p ω h m n s (.afterJump i') (.afterJump i') j + 1) c0) (s : F14.Side) :
    (∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z → ∀ d, ¬ Rel (z.frame.sideList s) (S j) (lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1) d) ∨
    ∃ (y : ℕ → ℤ) (B : ℝ), 0 < B ∧ Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 B) ∧
      ∀ᶠ j in atTop, ∀ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z → ∀ d, Rel (z.frame.sideList s) (S j) (lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1) d ↔ d = y j := by
  have E := Z.gen.env
  have ca : IsCut h r'.address (.afterJump i') := .after W.get rfl hj'
  have B : Apart p ω h m S r'.address (.beforeJump i') ∨ Anch p ω h m S r'.address (.beforeJump i') ∧ ∀ c0, ¬ ∀ᶠ j in atTop, ∃ z,
      mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z ∧ Rel (z.frame.sideList s) (S j) (lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1) c0 := by
    rcases K with K | K | ⟨rfl, K⟩
    · exact .inl K
    · exact .inr ⟨(K.ok.anch E.set).move E.set W.cut W.live (fun s => E.tops _ _ _ s .start W.cut) (.inl (P2257.jump_pos E W.get rfl hj')), fun c0 h => rim_land Z K ca h⟩
    · exact .inr ⟨(A rfl).move E.set W.cut W.live (fun s => E.tops _ _ _ s (A rfl).cut W.cut) K, same rfl (K.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le) s⟩
  rcases B with B | ⟨An, far⟩
  · refine .inl ?_
    filter_upwards [B, W.live] with j h1 ⟨c, _, h2, h3, _⟩ z hz d ⟨q, v, e, _, _, h4, h5⟩
    exact h1 z hz v (List.mem_map.2 ⟨_, h5, rfl⟩) ((mem_boundary (valid_state h2 h3 hz)).2 (.inr (.inr ⟨s, q, h4⟩)))
  have C := cls E.set r'.address
  obtain ⟨τ, hτ, a⟩ := An.side s
  have ku : KK p ω h m r'.address fun j => lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1 := C.addc (.low ca ca) 1
  rcases arcs_value C hτ a ku (by
    filter_upwards [one] with j o d d' ⟨z, hz, h1⟩ h2
    have h2 := (AtS.iff hz).1 h2
    obtain ⟨q, v, e, q1, q2, q3, q4⟩ := h1
    obtain ⟨q', v', e', q1', q2', q3', q4'⟩ := h2
    obtain rfl : q = q' := by omega
    cases q3.symm.trans q3'
    rw [← q2, ← q2', o _ _ _ q4 q4']) with h1 | ⟨y, ky, h1⟩
  · exact .inl (h1.mono fun j h z hz d hd => h d ⟨z, hz, hd⟩)
  · refine .inr ⟨y, ?_⟩
    have h2 : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z ∧
        Rel (z.frame.sideList s) (S j) (lw p ω h m r'.address s (.afterJump i') (.afterJump i') j + 1) (y j) := h1.mono fun j h => (h _).2 rfl
    have h3 : ∀ᶠ j in atTop, 0 ≤ y j := h2.mono fun j ⟨_, _, _, _, e, _, h, _⟩ => by omega
    rcases E.set.tame _ _ ky with ⟨c, h4⟩ | ⟨c, hc, h4⟩
    · exact (far c (by filter_upwards [h2, h4] with j a b; rwa [b] at a)).elim
    · refine ⟨c, lt_of_le_of_ne (ge_of_tendsto h4 ?_) hc.symm, h4, h1.mono fun j h z hz d => by rw [← h d, AtS.iff hz]⟩
      filter_upwards [h3, Z.gen.scale.eventually_gt_atTop 0] with j a b
      exact div_nonneg (by exact_mod_cast a) b.le

end CriticalFK.P2269
#print axioms CriticalFK.P2269.paired
