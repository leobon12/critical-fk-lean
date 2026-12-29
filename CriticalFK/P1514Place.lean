import CriticalFK.P1514Defs

/-! P1514: where a dart of a piece lies, and what a sweep or a terminal swallows. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- The sweep or terminal number `i` takes all of step `l` of the caller `n`. -/
def Covers (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) (r : MosaicRequest)
    (n : S12.Address) (l : ℕ) : Prop :=
  q[i]? = some r ∧ ((∃ u v, r = .sweep n u v) ∧ firstAt x P m q i ≤ l ∧ l < lastAt x P m q i ∨
    (∃ u, r = .terminal n u) ∧ firstAt x P m q i ≤ l)

theorem Covers.works {i r n l} (h : Covers x P m q i r n l) : Works q n i r := by
  obtain ⟨h0, ⟨⟨u, v, rfl⟩, -⟩ | ⟨⟨u, rfl⟩, -⟩⟩ := h
  · exact ⟨h0, rfl, .inl rfl⟩
  · exact ⟨h0, rfl, .inr (.inr ⟨u, rfl⟩)⟩

theorem Covers.address {i r n l} (h : Covers x P m q i r n l) : r.address = n := h.works.2.1

/-- A listed step which is swallowed is swallowed in every realization with the same order. -/
theorem Covers.same (E : Same x P y P' q m) {i r n} (hn : Named q n) {u} (hu : IsLab q n u)
    (h : Covers x P m q i r n (val x P m q n u)) : Covers y P' m q i r n (val y P' m q n u) := by
  have hw := h.works
  obtain ⟨h0, h⟩ := h
  have e1 := (E n hn (.first i) u ⟨r, hw⟩ hu).1
  have e2 := (E.lt hn hu (w := .last i) ⟨r, hw⟩).1
  rcases h with ⟨hk, h1, h2⟩ | ⟨hk, h1⟩
  · exact ⟨h0, .inl ⟨hk, e1 h1, e2 h2⟩⟩
  · exact ⟨h0, .inr ⟨hk, e1 h1⟩⟩

/-- A step between a listed step and the next one. -/
theorem Covers.next {i r n} {u} {l : ℕ} (hu : val x P m q n u ≤ l)
    (hw : ∀ w, IsLab q n w → val x P m q n u < val x P m q n w → l < val x P m q n w) :
    Covers x P m q i r n l ↔ Covers x P m q i r n (val x P m q n u) := by
  constructor <;> intro h <;> have hk := h.works <;> obtain ⟨h0, h⟩ := h
  · have e1 : firstAt x P m q i ≤ l → firstAt x P m q i ≤ val x P m q n u := fun h => by
      by_contra hn; exact absurd (hw (.first i) ⟨r, hk⟩ (not_le.1 hn)) (not_lt.2 h)
    rcases h with ⟨hk, h1, h2⟩ | ⟨hk, h1⟩
    · exact ⟨h0, .inl ⟨hk, e1 h1, hu.trans_lt h2⟩⟩
    · exact ⟨h0, .inr ⟨hk, e1 h1⟩⟩
  · rcases h with ⟨hk', h1, h2⟩ | ⟨hk', h1⟩
    · exact ⟨h0, .inl ⟨hk', h1.trans hu, hw (.last i) ⟨r, hk⟩ h2⟩⟩
    · exact ⟨h0, .inr ⟨hk', h1.trans hu⟩⟩

section one
variable {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- A whole flag which step `l` takes off is in the child or in one letter of the exposed ring. -/
theorem at_cases (hc : mosaicCaller x n = some c) {l : ℕ} {e z} (he : (mosaicTrace x n)[l]? = some e)
    (hz : mosaicState x n l = some z) {t} (ht : (.inl t) ∈ At x n l) :
    (.inl t) ∈ range e.child.dart ∨ ∃ side runs, e.step = .face side runs ∧ ∃ o < runs.length,
      P874.flagRange x t ⊆ (facePanel x.2.1 z e).slice o (o + 1) := by
  obtain ⟨z1, e1, hz1, he1, ht1, ht2⟩ := ht
  obtain rfl := Option.some.inj (hz.symm.trans hz1)
  obtain rfl := Option.some.inj (he.symm.trans he1)
  obtain ⟨z2, hz2, hpe, hx, -, -⟩ := step_data hc he
  obtain rfl := Option.some.inj (hz.symm.trans hz2)
  obtain ⟨g1, g2⟩ := exact_event hx hpe
  have hcell := P874.centre_mem (hx.good.range_subset ht1)
  have hcov := event_cover hx hpe
  cases hs : e.step with
  | bridge s j =>
    rw [hs] at hcov
    rcases hcov hcell with (h | h) | h
    · exact .inl (g1.good.centre_iff h)
    · exact (P874.edge_centre h).elim
    · exact (ht2 (g2.good.centre_iff h)).elim
  | face s runs =>
    rw [hs] at hcov
    rcases hcov.2 hcell with (h | h) | h
    · exact .inl (g1.good.centre_iff h)
    · refine .inr ⟨s, runs, rfl, ?_⟩
      obtain ⟨t1, ⟨i, -, a2, u, hu, htu⟩, w, hw⟩ := mem_iUnion₂.mp h
      obtain rfl := (P874.centre_flag hw.symm).2
      exact ⟨_, a2, fun p hp => mem_iUnion₂.mpr ⟨_, ⟨i, le_rfl, Nat.lt_succ_self _, u, hu, htu⟩, hp⟩⟩
    · exact (ht2 (g2.good.centre_iff h)).elim

theorem terminal_cell {i u z} (hz : mosaicState x n (readMosaicPiece x P q m i (.terminal n u)).first = some z) :
    (readMosaicPiece x P q m i (.terminal n u)).cell = z.disk.cell ∧
      (readMosaicPiece x P q m i (.terminal n u)).ownedDarts = range z.disk.dart := by
  have h : (readMosaicPiece x P q m i (.terminal n u)).after = some z := hz
  constructor
  · change ((readMosaicPiece x P q m i (.terminal n u)).after.map (·.disk.cell)).getD ∅ = _
    rw [h]; rfl
  · change ((readMosaicPiece x P q m i (.terminal n u)).after.map fun z => range z.disk.dart).getD ∅ = _
    rw [h]; rfl

theorem terminal_state {i u} (hv : (readMosaicPiece x P q m i (.terminal n u)).Valid P q m) :
    ∃ z, mosaicState x n (readMosaicPiece x P q m i (.terminal n u)).first = some z :=
  Option.isSome_iff_exists.mp hv.2.2.1

/-- What a terminal takes at a later state. -/
theorem swallow_st (hc : mosaicCaller x n = some c) {i u} (hv : (readMosaicPiece x P q m i (.terminal n u)).Valid P q m)
    {l : ℕ} (hl : (readMosaicPiece x P q m i (.terminal n u)).first ≤ l) :
    St x n l ⊆ (readMosaicPiece x P q m i (.terminal n u)).ownedDarts ∧
    ∀ t, (.inl t) ∈ St x n l → P874.flagRange x t ⊆ (readMosaicPiece x P q m i (.terminal n u)).cell := by
  obtain ⟨z, hz⟩ := terminal_state hv
  obtain ⟨h1, h2⟩ := terminal_cell hz
  have hx := (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hz).1
  have hsub : St x n l ⊆ range z.disk.dart := by
    rintro d ⟨w, hw, hd⟩
    exact (state_anti hc hl hz hw).2 hd
  rw [h1, h2]
  exact ⟨hsub, fun t ht => hx.good.range_subset (hsub ht)⟩

/-- **What a sweep or terminal takes at one of its steps.** -/
theorem swallow (hc : mosaicCaller x n = some c) {i r l} (hv : (readMosaicPiece x P q m i r).Valid P q m)
    (h : Covers x P m q i r n l) :
    (∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x n)[l]? = some e →
      range e.child.dart ⊆ (readMosaicPiece x P q m i r).ownedDarts) ∧
    ∀ t, (.inl t) ∈ At x n l → P874.flagRange x t ⊆ (readMosaicPiece x P q m i r).cell := by
  obtain ⟨h0, h⟩ := h
  rw [firstAt_eq h0, lastAt_eq h0] at h
  rcases h with ⟨⟨u, v, rfl⟩, h1, h2⟩ | ⟨⟨u, rfl⟩, h1⟩
  · refine ⟨fun e he d hd => ⟨e, ?_, hd⟩, fun t ht => ?_⟩
    · change e ∈ ((mosaicTrace x n).drop (readMosaicPiece x P q m i (.sweep n u v)).first).take
        ((readMosaicPiece x P q m i (.sweep n u v)).last - (readMosaicPiece x P q m i (.sweep n u v)).first)
      refine List.mem_of_getElem? (i := l - (readMosaicPiece x P q m i (.sweep n u v)).first) ?_
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h1]
      exact he
    · obtain ⟨z, e, hz, he, -⟩ := id ht
      have hcov := sweep_covers hc P q m i u v h1 h2 he hz
      obtain ⟨z', hz', hpe, hx, -, -⟩ := step_data hc he
      obtain rfl := Option.some.inj (hz.symm.trans hz')
      rcases at_cases hc he hz ht with h3 | ⟨side, runs, hs, o, -, h3⟩
      · exact ((exact_event hx hpe).1.good.range_subset h3).trans (subset_union_left.trans hcov)
      · refine (h3.trans ?_).trans (subset_union_right.trans hcov)
        unfold exposedOperation
        rw [hs]
        exact (slice_outer hs _ _).trans subset_union_left
  · obtain ⟨h2, h3⟩ := swallow_st hc hv h1
    refine ⟨fun e he => ?_, fun t ht => h3 t (at_sub l ht)⟩
    exact ((child_at hc he).trans (at_sub l)).trans h2

/-- **Where a dart of a piece lies.** -/
theorem place (hc : mosaicCaller x n = some c) {i r} (hi : q[i]? = some r) (hv : (readMosaicPiece x P q m i r).Valid P q m)
    (ha : r.address = n) (hr : ¬ IsCentral r) {d} (hd : d ∈ stuff (readMosaicPiece x P q m i r)) :
    (∃ l, Covers x P m q i r n l ∧ d ∈ At x n l) ∨
    ((∃ u, r = .terminal n u) ∧ d ∈ St x n (firstAt x P m q i)) ∨
    (r.isJump = true ∧ ∃ e, (mosaicTrace x n)[firstAt x P m q i]? = some e ∧
      d ∈ At x n (firstAt x P m q i) \ range e.child.dart) := by
  subst ha
  have jump : r.isJump = true → (∃ e, (mosaicTrace x r.address)[firstAt x P m q i]? = some e ∧
      d ∈ At x r.address (firstAt x P m q i) \ range e.child.dart) := by
    intro hj
    rw [firstAt_eq hi]
    obtain ⟨e, z, he, -⟩ := jump_read hc hj rfl hv
    exact ⟨e, he, jump_own hc hj rfl hv he hd⟩
  cases r with
  | central t u => exact (hr ⟨t, u, rfl⟩).elim
  | fresh a =>
    rcases stuff_cases hd with hd | ⟨t, -, ht⟩
    · exact hd.elim
    · exact ht.elim
  | sweep a u v =>
    obtain ⟨l, h1, h2, h3⟩ := sweep_own hc P q m i u v hd
    exact .inl ⟨l, ⟨hi, .inl ⟨⟨u, v, rfl⟩, by rw [firstAt_eq hi]; exact h1, by rw [lastAt_eq hi]; exact h2⟩⟩, h3⟩
  | terminal a u => exact .inr (.inl ⟨⟨u, rfl⟩, by rw [firstAt_eq hi]; exact stop_own hc P q m i u hd⟩)
  | bridge a ε => exact .inr (.inr ⟨rfl, jump rfl⟩)
  | face a ε => exact .inr (.inr ⟨rfl, jump rfl⟩)
  | chunk a ε t u => exact .inr (.inr ⟨rfl, jump rfl⟩)

theorem st_at_le (hc : mosaicCaller x n = some c) {l T : ℕ} {d} (h1 : d ∈ At x n l) (h2 : d ∈ St x n T) : T ≤ l := by
  by_contra h
  exact Set.disjoint_left.mp (at_st hc (not_le.1 h)) h1 h2

/-- A dart of a piece which step `l` takes off: the piece swallows the step, or it is a jump there. -/
theorem place_at (hc : mosaicCaller x n = some c) {i r} (hi : q[i]? = some r) (hv : (readMosaicPiece x P q m i r).Valid P q m)
    (ha : r.address = n) (hr : ¬ IsCentral r) {d} (hd : d ∈ stuff (readMosaicPiece x P q m i r)) {l} (hl : d ∈ At x n l) :
    Covers x P m q i r n l ∨ (r.isJump = true ∧ firstAt x P m q i = l ∧
      ∀ e : PeelEvent (ST1.representative x.2.1.1.1), (mosaicTrace x n)[l]? = some e → d ∉ range e.child.dart) := by
  have hself : ∀ {l'}, d ∈ At x n l' → l' = l := fun h => by
    by_contra h'
    exact Set.disjoint_left.mp (at_disj hc h') h hl
  rcases place hc hi hv ha hr hd with ⟨l', h1, h2⟩ | ⟨hk, h2⟩ | ⟨hj, e, he, h2, h3⟩
  · exact .inl (hself h2 ▸ h1)
  · exact .inl ⟨hi, .inr ⟨hk, st_at_le hc hl h2⟩⟩
  · have h4 := hself h2
    refine .inr ⟨hj, h4, fun e' he' => ?_⟩
    rw [h4] at he
    rwa [Option.some.inj (he'.symm.trans he)]
end one

end CriticalFK.P1514
