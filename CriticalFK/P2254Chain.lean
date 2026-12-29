import CriticalFK.P2254Step
import CriticalFK.P2254Run

/-! P2254, for `P2180.Gap1`: the labels of a passage, seen from every caller on which a later piece works: finitely many arcs, each empty or long, on the two
sides with their target (`Mine`) and on the rim (`Rimmed`). The line of callers is that of `P1647.seen_by`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2254
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral)
open P1680 (Parent)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- **The labels of `S j` at the caller `n` at the time `t`**: `P1647.Anch`, and every arc on a side with its target is empty or long. -/
structure Mine (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  anch : Anch p ω h m S n t
  runs : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (QS p ω h m n s) τ fun j k d => AtS p ω h m n t j fun z => Ext z.frame s (S j) k d

/-- **The labels of `S j` on the rim of `n`.** -/
structure Rimmed (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  rim : RimOK p ω h m S n
  runs : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (fun lo hi => ∃ n₁, Parent p ω h m n₁ n ∧ QR p ω h m n₁ n lo hi) τ
    fun j k d => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d

theorem live_here {t : MosaicTime} (h : Live p ω h m n t) : Here p ω n := h.mono fun _ ⟨c, _, h, _⟩ => ⟨c, h⟩

/-- The caller meets no label. -/
theorem Rimmed.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : Rimmed p ω h m S n := by
  refine ⟨.none hl, 1, .inl rfl, .none ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d ⟨c', h4, q, v, e, _, _, h5, h6⟩
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

theorem lw_len {t : MosaicTime} (s : F14.Side) (j : ℕ) : lw p ω h m n s t t j = sideLen (p.finite j ω) n (stp p ω h m n t j) s := by
  simp only [lw, lowAt]; rw [low_self]

variable (E : Gen p ω h m)
include E

/-- **Later cuts.** -/
theorem Mine.move {t t' : MosaicTime} (A : Mine p ω h m S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) : Mine p ω h m S n t' := by
  have W : Wn p ω h m n t t' := ⟨A.anch.cut, ht, ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le⟩
  refine ⟨A.anch.move E.env.set ht hl (fun s => E.env.tops n _ _ s A.anch.cut ht) ho, fun s => ?_⟩
  obtain ⟨τ, hτ, a⟩ := A.runs s
  refine ⟨τ, hτ, (a.lt (w := fun j => lw p ω h m n s t t' j + 1) fun lo hi q => q.move E (live_here hl) W).congr ?_⟩
  filter_upwards [A.anch.live, hl, W.le, A.anch.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6 k d
  rw [AtS.iff h3, AtS.iff h4, ext_later h1 h2 h5 h3 h4 ((AtS.iff h3).1 h6)]
  rfl

/-- **From the rim to the two sides at the start.** -/
theorem Rimmed.anch (A : Rimmed p ω h m S n) : Mine p ω h m S n .start := by
  have B := A.rim.anch E.env.set
  refine ⟨B, fun s => ?_⟩
  obtain ⟨τ, hτ, a⟩ := A.runs
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z := by
    filter_upwards [A.rim.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, -⟩ := rim_of h1 h2
    exact ⟨c, z, h1, R.state, R⟩
  have some_iff : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {k d : ℤ}, mosaicCaller (p.finite j ω) n = some c →
      ((∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel c.disk.boundary (S j) k d) := by
    intro j c k d hc
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩
  cases s with
  | right =>
    have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.fwd (Q' := QS p ω h m n .right) (u := fun j => targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
      (w := fun j => lw p ω h m n .right .start .start j + 1) fun lo hi ⟨n₁, H, q⟩ => (q.start E H hε).1
    refine ⟨τ, hτ, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, h1, h2, R⟩ k d
    rw [AtS.iff h2, (ext_start R k d).1, some_iff h1, some_iff h1, lw_len, zero_mul, one_mul, sub_zero]
    rfl
  | left =>
    have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.bwd (Q' := QS p ω h m n .left) (u := fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
      (w := fun j => lw p ω h m n .left .start .start j + 1) fun lo hi ⟨n₁, H, q⟩ => (q.start E H hε).2
    refine ⟨-τ, by omega, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, h1, h2, R⟩ k d
    rw [AtS.iff h2, (ext_start R k d).2, some_iff h1, some_iff h1, lw_len, zero_mul, one_mul, add_zero]
    rfl

/-- **From a caller to the rim of a child.** -/
theorem Mine.child {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Mine p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : Rimmed p ω h m S n' := by
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.anch.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have hd := born_designated E.env.set.ready hb
  have R := A.anch.child E.env.set hr ha hj hb hl hk
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side E.env.set hr ha hj (by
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
    refine ⟨R, ?_⟩
    obtain ⟨τ, hτ, a⟩ := A.runs s
    cases s with
    | left =>
      refine ⟨-τ, by omega, (a.bwd (v := fun _ => 0) fun lo hi q => ⟨n, H, (q.child E hn' H cb ca e).1⟩).congr ?_⟩
      filter_upwards [num] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ k d
      rw [AtS.iff h6, h8, h9]
      have := ext_child h3 h4 h7 (S j) k d
      try dsimp only at this
      rw [← this]
      constructor
      · exact fun h => ⟨c', h1, by rwa [h2]⟩
      · rintro ⟨c'', h11, h12⟩; cases h1.symm.trans h11; rwa [h2] at h12
    | right =>
      refine ⟨τ, hτ, (a.fwd (v := fun _ => 0) fun lo hi q => ⟨n, H, (q.child E hn' H cb ca e).2⟩).congr ?_⟩
      filter_upwards [num] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ k d
      rw [AtS.iff h6, h8, h9]
      have := ext_child h3 h4 h7 (S j) k d
      try dsimp only at this
      rw [← this]
      constructor
      · exact fun h => ⟨c', h1, by rwa [h2]⟩
      · rintro ⟨c'', h11, h12⟩; cases h1.symm.trans h11; rwa [h2] at h12

/-- **From a caller to the rim of a named child** which is born later. -/
theorem Mine.kid {t : MosaicTime} (A : Mine p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    Rimmed p ω h m S (P873.child n s) := by
  have T := typ_of E.env.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.env.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P1514.OfKind true s) := by
    filter_upwards [hb, trace_pos E.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
    obtain ⟨c, e, h2, h3, rfl⟩ := birth_full hd
    obtain ⟨z, hz, -⟩ := step_data h2 h3
    obtain ⟨e', _, -, h4, -, -, -, h5⟩ := birth_data hd
    cases h3.symm.trans h4
    exact ⟨z, e, ⟨⟨by rw [← h1] at hz; exact hz, by rw [← h1] at h3; exact h3⟩, c, h2, hd⟩, h5⟩
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have B := A.move E (.before hi ha hjmp) hl (ho.imp (fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
    fun h1 => by filter_upwards [h1, hb] with j a b; rwa [b])
  refine B.child E hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
  by_cases hk : P1514.OfKind true s
  · refine .inl (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    exact h2.2 hk
  · refine .inr (born.mono fun j ⟨z, e, h1, h2⟩ z' e' h3 => ?_)
    cases h1.1.2.symm.trans h3.2
    cases hs : e'.step with
    | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
    | bridge a b => exact ⟨a, b, rfl⟩

/-- A line of children from a rim. -/
theorem Rimmed.down {b : S12.Address} (hu : Under b n') (A : Rimmed p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : Rimmed p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).anch E).kid E hj h0 hf hr ?_
    rcases order (typ_of E.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

section source
variable {i0 : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i0]? = some (.sweep n t u)) (s0 : F14.Side)
include hi

/-- **The labels created by the sweep** at its end. -/
theorem sweep_mine : Mine p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) n u := by
  have hm := List.mem_of_getElem? hi
  have G := sweep_states E.env hi
  have W : Wn p ω h m n t u := ⟨.sweep_first hm, .sweep_last hm, G.mono fun j ⟨_, _, _, _, _, _, _, h⟩ => h.le⟩
  refine ⟨sweep_anch E.env hi s0, fun s => ⟨-1, .inr rfl, ?_⟩⟩
  by_cases hs : s = s0
  · subst hs
    refine .one (c := fun j => lw p ω h m n s u u j + 1) (QS.sweep E (G.mono fun j ⟨c, _, _, h, _⟩ => ⟨c, h⟩) s W) ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s (newLabels_eq h3 h4), lw_len]
    simp only [true_and]; rfl
  · refine .none ?_
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ k d
    rw [AtS.iff h4, ext_sweep h1 h2 h5.le h3 h4 s0 (newLabels_eq h3 h4)]
    exact fun h => hs h.1

/-- **What a working piece sees of the labels of the sweep** (`P1647.seen_by`, with long arcs). -/
theorem seen_long {i' : ℕ} {r' : MosaicRequest} (hi' : (mosaicRequests h)[i']? = some r') (h0 : ¬ IsCentral r') (hf : ∀ a, r' ≠ .fresh a) {t' : MosaicTime}
    (hw : P1514.Works (mosaicRequests h) r'.address i' r')
    (ht' : ∀ᶠ j in atTop, stp p ω h m r'.address t' j = (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first)
    (hc' : IsCut h r'.address t') (hl' : Live p ω h m r'.address t') :
    Apart p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' ∨
      (Mine p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address t' ∧
        ((∀ᶠ j in atTop, 0 < stp p ω h m r'.address t' j) ∨ Rimmed p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) r'.address)) := by
  have T := typ_of E.env.set
  have hnc : ¬ IsCentral (.sweep n t u) := by rintro ⟨_, _, h⟩; cases h
  have hn : Named (mosaicRequests h) n := named_of_occurs (occurs_of hi hnc)
  have hn' : Named (mosaicRequests h) r'.address := named_of_occurs (occurs_of hi' h0)
  have G := sweep_states E.env hi
  have w0 : P1514.Works (mosaicRequests h) n i0 (.sweep n t u) := ⟨hi, rfl, .inl rfl⟩
  have lab : ∀ j, vl p ω h m n (.last i0) j = stp p ω h m n u j := fun j => by rw [vl, P1514.val, lastAt_eq hi]; rfl
  have mem : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧
      mosaicState (p.finite j ω) n (stp p ω h m n u j) = some w ∧ stp p ω h m n t j < stp p ω h m n u j ∧
      ∀ v ∈ Lb (newLabels (p.finite j ω) (p.scale j) h m n t u s0), v ∈ w.disk.boundary ∧ v ∉ z.disk.boundary := by
    filter_upwards [G] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩
    refine ⟨c, z, w, h1, h3, h4, h5, fun v hv => ?_⟩
    rw [newLabels_eq h3 h4] at hv
    obtain ⟨⟨v, d⟩, h6, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h7, h8⟩ := List.mem_filter.1 h6
    refine ⟨(mem_boundary (valid_state h1 h2 h4)).2 ?_, by simpa using h8⟩
    rcases mem_sideLabels.1 h7 with ⟨-, h9⟩ | ⟨k, -, h9⟩
    · exact .inl h9
    · exact .inr (.inr ⟨s0, k, h9⟩)
  by_cases e1 : r'.address = n
  · rcases order T hn (u := .last i0) (w := .first i') ⟨_, w0⟩ ⟨r', e1 ▸ hw⟩ with k | k | k
    rotate_right
    · refine .inl ?_
      filter_upwards [mem, k, ht', sit_ev T, E.env.adm] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 h7 S hA y hy v hv hm
      refine (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inl ⟨e1, ?_⟩) (h5 v hv).1 hm)
      rw [h7]
      rw [lab, vl, P1514.val, firstAt_eq hi'] at h6
      by_cases hii : i' = i0
      · subst hii
        obtain rfl := Option.some.inj (hi.symm.trans hi')
        exact le_rfl
      · have hs := (adm_of hA).separate i0 _ i' r' hi hi' (Ne.symm hii)
        have hle : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').first ≤
            (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i' r').last := by
          have hv := S.valid i' r' hi'
          rcases hw.2.2 with k | k | ⟨t1, k⟩
          · cases r' <;> simp [MosaicRequest.isSweep] at k
            exact hv.2.2.2.2.2.1.le
          · rw [(jump_first k hi' hv).2]; omega
          · cases r' <;> first | (cases k; done) | exact le_rfl
        have h8 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).first = stp p ω h m n t j := rfl
        have h9 : (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i0 (.sweep n t u)).last = stp p ω h m n u j := rfl
        unfold MosaicPiece.Separate at hs
        rw [request_eq, request_eq] at hs
        cases r' with
        | central a b => exact (h0 ⟨a, b, rfl⟩).elim
        | fresh a => exact (hf a rfl).elim
        | terminal a b => have := hs e1.symm; omega
        | sweep a b c => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                         · omega
                         · cases k
        | bridge a b => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                        · omega
                        · cases k
        | face a b => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                      · omega
                      · cases k
        | chunk a b c d => rcases hs e1.symm with k | k | ⟨k, -⟩; · omega
                           · omega
                           · cases k
    all_goals
      refine .inr ?_
      have ev : ∀ᶠ j in atTop, vl p ω h m n (.first i') j = stp p ω h m r'.address t' j := ht'.mono fun j hj => by
        rw [vl, P1514.val, firstAt_eq hi', hj]
      rw [e1] at ev hc' hl' ⊢
      refine ⟨(sweep_mine E hi s0).move E hc' hl' ?_, .inl ?_⟩
      · first
        | exact .inl (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
        | exact .inr (by filter_upwards [k, ev] with j a b; rwa [lab, b] at a)
      · filter_upwards [k, ev, G] with j a b ⟨_, _, _, _, _, _, _, c⟩
        rw [lab, b] at a; omega
  by_cases e2 : ∃ s, Under (P873.child n s) r'.address
  · obtain ⟨s, hu⟩ := e2
    have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hi' h0).up hu
    have R : Rimmed p ω h m (fun j => newLabels (p.finite j ω) (p.scale j) h m n t u s0) (P873.child n s) := by
      rcases order T hn (u := .last i0) (w := .birth s) ⟨_, w0⟩ hoc with k | k | k
      · exact (sweep_mine E hi s0).kid E hi' h0 hf hu (.inl (k.mono fun j hj => by rwa [lab] at hj))
      · exact (sweep_mine E hi s0).kid E hi' h0 hf hu (.inr (k.mono fun j hj => by rwa [lab] at hj))
      · refine .none ?_
        filter_upwards [mem, k, trace_pos E.env (named_of_occurs hoc)] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ h6 ⟨c', h7, h8⟩
        refine ⟨c', h7, h8, fun d hd hm => ?_⟩
        obtain ⟨e, c1, -, -, -, k1, k2, -⟩ := birth_data h7
        rw [← nameDarts_eq h7, k1] at hd
        obtain ⟨d', hd', h9⟩ := slot_of (h5 _ hm).1
        obtain rfl := P656.sideNumber_injective h9
        rw [lab] at h6
        exact Set.disjoint_left.mp (at_st h1 h6) (k2 hd) ⟨w, h3, hd'⟩
    have R' := R.down E hu hi' h0 hf .refl
    refine .inr ⟨(R'.anch E).move E hc' hl' ?_, .inr R'⟩
    rcases order T hn' (u := .zero) (w := .first i') trivial ⟨r', hw⟩ with k | k | k
    · exact .inl (by filter_upwards [k, ht'] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq hi'] at a)
    · exact .inr (by filter_upwards [k, ht'] with j a b; rw [b]; rwa [vl, vl, P1514.val, P1514.val, firstAt_eq hi'] at a)
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim
  · refine .inl ?_
    filter_upwards [mem, sit_ev T, E.env.adm, trace_pos E.env hn'] with j ⟨c, z, w, h1, h2, h3, h4, h5⟩ S hA ⟨c', h6, _⟩ y hy v hv hm
    rcases nest S (births_of S (adm_of hA).unique) hn hn' with k | k | k | k
    · exact e1 k.symm
    · exact e2 k
    · exact (h5 v hv).2 (none_above S hn' h1 h2 h3 h4.le hy (.inr k) (h5 v hv).1 hm)
    · obtain ⟨d, hd, e⟩ := mem_name h1 h3 (h5 v hv).1
      obtain ⟨d', hd', e'⟩ := mem_name h6 hy hm
      obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
      exact Set.disjoint_left.mp k hd hd'
end source

end CriticalFK.P2254
