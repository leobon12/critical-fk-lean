import CriticalFK.P865Shape
import CriticalFK.P2263Step
import CriticalFK.P2254Run

/-! P2263, part 3: the labels of a list, seen from every caller below: finitely many arcs, each empty or long, on the two sides with their target (`Mine`) and on the rim (`Rimmed`).
This is `P2254Chain` with ring cuts, and with rims on which an arc may pass the root (then the place 0 is read as the place N). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2263
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2254 (Clear Wn lw Runs Ext ext_later ext_start ext_child)
open P873 (IsCentral)
open P1680 (Parent)

/-- Two readings of an arc on the right side of the target; places N and 0 are the same. -/
theorem wrap_right {R : ℤ → Prop} {T N k w : ℤ} (hR : ∀ k, R k → 0 ≤ k ∧ k ≤ N) (h0 : 0 < T) (h1 : T < N) (hw : w ≤ N) :
    (((R (T + k) ∧ 0 ≤ k) ∧ k < w) ∨ ((R (T - N + k) ∧ 0 ≤ k) ∧ k < w)) ↔
      ((((0 ≤ T + k ∧ T + k < N) ∧ (R (T + k) ∨ R (T + k + N))) ∧ 0 ≤ k) ∧ k < w) ∨
      (((0 ≤ T - N + k ∧ T - N + k < N) ∧ (R (T - N + k) ∨ R (T - N + k + N))) ∧ 0 ≤ k) ∧ k < w := by
  have e1 : T - N + k + N = T + k := by ring
  rw [e1]
  constructor
  · rintro (⟨⟨q, h2⟩, h3⟩ | ⟨⟨q, h2⟩, h3⟩)
    · have := hR _ q
      by_cases h4 : T + k < N
      · exact .inl ⟨⟨⟨⟨by omega, h4⟩, .inl q⟩, h2⟩, h3⟩
      · exact .inr ⟨⟨⟨⟨by omega, by omega⟩, .inr q⟩, h2⟩, h3⟩
    · have := hR _ q
      exact .inr ⟨⟨⟨⟨by omega, by omega⟩, .inl q⟩, h2⟩, h3⟩
  · rintro (⟨⟨⟨-, q | q⟩, h2⟩, h3⟩ | ⟨⟨⟨-, q | q⟩, h2⟩, h3⟩)
    · exact .inl ⟨⟨q, h2⟩, h3⟩
    · have := hR _ q; omega
    · exact .inr ⟨⟨q, h2⟩, h3⟩
    · exact .inl ⟨⟨q, h2⟩, h3⟩

theorem wrap_left {R : ℤ → Prop} {T N k w : ℤ} (hR : ∀ k, R k → 0 ≤ k ∧ k ≤ N) (h0 : 0 < T) (h1 : T < N) (hw : w ≤ N) :
    (((R (T - k) ∧ 0 ≤ k) ∧ k < w) ∨ ((R (T + N - k) ∧ 0 ≤ k) ∧ k < w)) ↔
      ((((0 ≤ T - k ∧ T - k < N) ∧ (R (T - k) ∨ R (T - k + N))) ∧ 0 ≤ k) ∧ k < w) ∨
      (((0 ≤ T + N - k ∧ T + N - k < N) ∧ (R (T + N - k) ∨ R (T + N - k + N))) ∧ 0 ≤ k) ∧ k < w := by
  have e1 : T - k + N = T + N - k := by ring
  rw [e1]
  constructor
  · rintro (⟨⟨q, h2⟩, h3⟩ | ⟨⟨q, h2⟩, h3⟩)
    · have := hR _ q
      exact .inl ⟨⟨⟨⟨by omega, by omega⟩, .inl q⟩, h2⟩, h3⟩
    · have := hR _ q
      by_cases h4 : T + N - k < N
      · exact .inr ⟨⟨⟨⟨by omega, h4⟩, .inl q⟩, h2⟩, h3⟩
      · exact .inl ⟨⟨⟨⟨by omega, by omega⟩, .inr q⟩, h2⟩, h3⟩
  · rintro (⟨⟨⟨-, q | q⟩, h2⟩, h3⟩ | ⟨⟨⟨-, q | q⟩, h2⟩, h3⟩)
    · exact .inl ⟨⟨q, h2⟩, h3⟩
    · exact .inr ⟨⟨q, h2⟩, h3⟩
    · exact .inr ⟨⟨q, h2⟩, h3⟩
    · have := hR _ q; omega

/-- What holds between the ends of every arc holds on the arcs. -/
theorem _root_.CriticalFK.P2254.Runs.bound {Q : (ℕ → ℤ) → (ℕ → ℤ) → Prop} {τ : ℤ} {R : ℕ → ℤ → ℤ → Prop} (H : Runs Q τ R) {B : ℕ → ℤ → Prop}
    (h : ∀ lo hi, Q lo hi → ∀ᶠ j in atTop, ∀ k, lo j ≤ k → k < hi j → B j k) : ∀ᶠ j in atTop, ∀ k d, R j k d → B j k := by
  obtain ⟨L, h1, h2⟩ := H
  have h3 : ∀ᶠ j in atTop, ∀ a ∈ L.toFinset, ∀ k, a.1 j ≤ k → k < a.2.1 j → B j k :=
    (Finset.eventually_all _).2 fun a ha => h _ _ (h1 a (List.mem_toFinset.1 ha))
  filter_upwards [h2, h3] with j a b k d hk
  obtain ⟨x, hx, k1, k2, -⟩ := (a k d).1 hk
  exact b x (List.mem_toFinset.2 hx) k k1 k2

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- **The labels of `S j` at the caller `n` at the time `t`**: `P1647.Anch`, and every arc on a side with its target is empty or long. -/
structure Mine (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  anch : Anch p ω h m S n t
  runs : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Runs (QS p ω h m n s) τ fun j k d => AtS p ω h m n t j fun z => Ext z.frame s (S j) k d

/-- **The labels of `S j` on the rim of `n`**; the place N is the place 0. -/
structure Rimmed (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  rim : RimOK p ω h m S n
  runs : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ ∃ R, Runs (QR p ω h m n) τ R ∧ ∀ᶠ j in atTop, ∀ c, mosaicCaller (p.finite j ω) n = some c → ∀ k d,
    Rel c.disk.boundary (S j) k d ↔ (0 ≤ k ∧ k < rimLen (p.finite j ω) n) ∧ (R j k d ∨ R j (k + rimLen (p.finite j ω) n) d)

theorem live_here {t : MosaicTime} (h : Live p ω h m n t) : Here p ω n := h.mono fun _ ⟨c, _, h, _⟩ => ⟨c, h⟩

/-- The caller meets no label. -/
theorem Rimmed.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : Rimmed p ω h m S n := by
  refine ⟨.none hl, 1, .inl rfl, fun _ _ _ => False, .none (.of_forall fun _ _ _ h => h), ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ c' h4 k d
  cases h1.symm.trans h4
  refine ⟨fun ⟨q, v, e, _, _, h5, h6⟩ => ?_, fun h => h.2.elim False.elim False.elim⟩
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact (h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)).elim

theorem lw_len {t : MosaicTime} (s : F14.Side) (j : ℕ) : lw p ω h m n s t t j = sideLen (p.finite j ω) n (stp p ω h m n t j) s := by
  simp only [lw, lowAt]; rw [low_self]

variable (E : Sure p ω h m)
include E

/-- **Later cuts.** -/
theorem Mine.move {t t' : MosaicTime} (A : Mine p ω h m S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) : Mine p ω h m S n t' := by
  have W : Wn p ω h m n t t' := ⟨A.anch.cut, ht, ho.elim (fun h => h.mono fun _ h => h.le) fun h => h.mono fun _ h => h.le⟩
  refine ⟨A.anch.move E.gen.env.set ht hl (fun s => E.gen.env.tops n _ _ s A.anch.cut ht) ho, fun s => ?_⟩
  obtain ⟨τ, hτ, a⟩ := A.runs s
  refine ⟨τ, hτ, (a.lt (w := fun j => lw p ω h m n s t t' j + 1) fun lo hi q => q.move E (live_here hl) W).congr ?_⟩
  filter_upwards [A.anch.live, hl, W.le, A.anch.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6 k d
  rw [AtS.iff h3, AtS.iff h4, ext_later h1 h2 h5 h3 h4 ((AtS.iff h3).1 h6)]
  rfl

/-- The target stands inside the rim. -/
theorem tgt_pos (hn : Here p ω n) (h0 : ∀ᶠ j in atTop, 0 ≤ targetAt (p.finite j ω) n) : ∀ᶠ j in atTop, 0 < targetAt (p.finite j ω) n := by
  have A : Ab p ω h m n fun _ => 0 := ⟨.const n 0, fun _ => 0, 0, [], .inl ⟨0, .of_forall fun _ => rfl⟩, by simp, .of_forall fun j => by simp [nums, P1681.numSum]⟩
  rcases (gT E hn A).1 with h1 | ⟨c, hc, h1⟩
  · exact (tgt_far E hn A ⟨0, by filter_upwards [h0, h1] with j a b; omega⟩).elim
  · filter_upwards [(top_of E.gen.scale hc h1).eventually_gt_atTop 0] with j hj
    have : 0 < targetAt (p.finite j ω) n - 0 := by exact_mod_cast hj
    omega

/-- **From the rim to the two sides at the start.** -/
theorem Rimmed.anch (A : Rimmed p ω h m S n) : Mine p ω h m S n .start := by
  have B := A.rim.anch E.gen.env.set
  refine ⟨B, fun s => ?_⟩
  obtain ⟨τ, hτ, R₀, a, hR⟩ := A.runs
  have hn := A.rim.here
  have bd := a.bound (B := fun j k => 0 ≤ k ∧ k ≤ rimLen (p.finite j ω) n) fun lo hi q => by
    filter_upwards [q.lo0, q.hiN] with j h1 h2 k h3 h4; exact ⟨h1.trans h3, by omega⟩
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z := by
    filter_upwards [A.rim.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, -⟩ := rim_of h1 h2
    exact ⟨c, z, h1, R.state, R⟩
  have tp := tgt_pos E hn (both.mono fun j ⟨c, z, _, _, R⟩ => R.target.1)
  cases s with
  | right =>
    have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.fwd (Q' := QS p ω h m n .right) (u := fun j => targetAt (p.finite j ω) n - ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
      (w := fun j => lw p ω h m n .right .start .start j + 1) fun lo hi q => (q.start E hn hε).1
    refine ⟨τ, hτ, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
    filter_upwards [both, hR, bd, tp] with j ⟨c, z, h1, h2, R⟩ h3 h4 h5 k d
    have h6 := R.target
    have h7 := R.per
    have h8 : (0:ℤ) ≤ sideLen (p.finite j ω) n 0 .left := Int.natCast_nonneg _
    rw [AtS.iff h2, (ext_start R k d).1, h3 c h1, h3 c h1, lw_len, zero_mul, one_mul, sub_zero]
    exact wrap_right (R := fun k => R₀ j k d) (fun k h => h4 k d h) h5 h6.2.1 (w := sideLen (p.finite j ω) n 0 .right + 1) (by omega)
  | left =>
    have one : ∀ ε : ℤ, ε = 0 ∨ ε = 1 → _ := fun ε hε => a.bwd (Q' := QS p ω h m n .left) (u := fun j => targetAt (p.finite j ω) n + ε * rimLen (p.finite j ω) n) (v := fun _ => 0)
      (w := fun j => lw p ω h m n .left .start .start j + 1) fun lo hi q => (q.start E hn hε).2
    refine ⟨-τ, by omega, ((one 0 (.inl rfl)).or (one 1 (.inr rfl))).congr ?_⟩
    filter_upwards [both, hR, bd, tp] with j ⟨c, z, h1, h2, R⟩ h3 h4 h5 k d
    have h6 := R.target
    have h7 := R.per
    have h8 : (0:ℤ) ≤ sideLen (p.finite j ω) n 0 .right := Int.natCast_nonneg _
    rw [AtS.iff h2, (ext_start R k d).2, h3 c h1, h3 c h1, lw_len, zero_mul, one_mul, add_zero]
    exact wrap_left (R := fun k => R₀ j k d) (fun k h => h4 k d h) h5 h6.2.1 (w := sideLen (p.finite j ω) n 0 .left + 1) (by omega)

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
  have hd := born_designated E.gen.env.set.ready hb
  have R := A.anch.child E.gen.env.set hr ha hj hb hl hk
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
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
    refine ⟨R, ?_⟩
    obtain ⟨τ, hτ, a⟩ := A.runs s
    cases s with
    | left =>
      refine ⟨-τ, by omega, _, a.bwd (v := fun _ => 0) fun lo hi q => (q.child E hn' H cb ca e).1, ?_⟩
      filter_upwards [num] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ c'' h11 k d
      cases h1.symm.trans h11
      have := ext_child h3 h4 h7 (S j) k d
      dsimp only at this
      rw [AtS.iff h6, h8, h9, h2, this]
      constructor
      · exact fun h => ⟨⟨h.1.2, h.2⟩, .inl h⟩
      · rintro ⟨⟨h12, h13⟩, h | h⟩
        · exact h
        · have := h.2; omega
    | right =>
      refine ⟨τ, hτ, _, a.fwd (v := fun _ => 0) fun lo hi q => (q.child E hn' H cb ca e).2, ?_⟩
      filter_upwards [num] with j ⟨c, z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ c'' h11 k d
      cases h1.symm.trans h11
      have := ext_child h3 h4 h7 (S j) k d
      dsimp only at this
      rw [AtS.iff h6, h8, h9, h2, this]
      constructor
      · exact fun h => ⟨⟨h.1.2, h.2⟩, .inl h⟩
      · rintro ⟨⟨h12, h13⟩, h | h⟩
        · exact h
        · have := h.2; omega

/-- **From a caller to the rim of a named child** which is born later. -/
theorem Mine.kid {t : MosaicTime} (A : Mine p ω h m S n t) {s j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hu : Under (P873.child n s) r0.address)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < birthStep (p.finite j ω) n s) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = birthStep (p.finite j ω) n s) :
    Rimmed p ω h m S (P873.child n s) := by
  have T := typ_of E.gen.env.set
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  obtain ⟨i, r, hi, ha, hjmp, hd⟩ := birth_request T E.gen.env.adm hj h0 hf hu
  have hb : ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s := hd.mono fun j hj => by simp [stp, requestStep, hj]
  have born : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e ∧ ((∃ a b, e.step = .face a b) ↔ P865.OfKind true s) := by
    filter_upwards [hb, trace_pos E.gen.env (named_of_occurs hoc)] with j h1 ⟨d, hd, _⟩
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
  refine B.child E hi ha hjmp (born.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩) ((trace_pos E.gen.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) ?_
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
theorem Rimmed.down {b : S12.Address} (hu : Under b n') (A : Rimmed p ω h m S b) {j0 : ℕ} {r0 : MosaicRequest}
    (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a) (hr : Under n' r0.address) : Rimmed p ω h m S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hoc : Occurs (mosaicRequests h) (P873.child v s) := (occurs_of hj h0).up hr
    refine ((ih (.head ⟨s, rfl⟩ hr)).anch E).kid E hj h0 hf hr ?_
    rcases order (typ_of E.gen.env.set) (named_parent hoc) (u := .zero) (w := .birth s) trivial hoc with k | k | k
    · exact .inl k
    · exact .inr k
    · obtain ⟨j, hj⟩ := k.exists; exact (Nat.not_lt_zero _ hj).elim

end CriticalFK.P2263
#print axioms CriticalFK.P2263.Rimmed.down
