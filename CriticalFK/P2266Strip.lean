import CriticalFK.P2266Old
import CriticalFK.P2254Step
import CriticalFK.P2254Run

/-! P2266, part 3. A list S which sits as one arc on the sides of a caller sits as one arc on the rims of the bridge children behind it (`Strip`), as long as their source is the slot 0; the ends of the arc are readings without ring cuts, and the arc is empty or long
(`QS`, `QR` of P2254). A caller whose source is not the slot 0 is fresh, and then no fresh caller below it sees a label of S (`Held`). So a fresh caller below sees one arc, or nothing (`Track.fresh`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2266
open I01 S08 P799 P961 P965 P1153 P1374 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral child)
open P1680 (Parent)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)} {ε : ℤ}

/-- One arc on the side s, the target in front of it. -/
def Side (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (ε : ℤ) (n : S12.Address) (t : MosaicTime) (s : F14.Side) : Prop :=
  ∃ lo hi K, QS p ω h m n s lo hi ∧ K0 p ω h m n K ∧ ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (S j)) z.disk ∧
    ∀ k d, Ext z.frame s (S j) k d ↔ lo j ≤ k ∧ k < hi j ∧ d = K j + ε * dir s * k

/-- One arc on the rim of n, a bridge child of n₁. -/
def Strip (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (ε : ℤ) (n₁ n : S12.Address) : Prop :=
  ∃ lo hi K, QR p ω h m n₁ n lo hi ∧ K0 p ω h m n₁ K ∧ ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (S j)) c.disk ∧
    ∀ k d, Rel c.disk.boundary (S j) k d ↔ lo j ≤ k ∧ k < hi j ∧ d = K j + ε * k

/-- What is known at a caller below. -/
def Track (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (ε : ℤ) (n : S12.Address) : Prop :=
  (∃ n₁, Parent p ω h m n₁ n ∧ Strip p ω h m S ε n₁ n) ∨ ∀ᶠ j in atTop, Held (p.finite j ω) (S j) n ∧ ∀ c, mosaicCaller (p.finite j ω) n = some c → c.fresh = true → ∀ v ∈ Lb (S j), v ∉ c.disk.boundary

variable (E : Gen p ω h m)
include E

/-- The empty arc. -/
theorem QS.empty (hn : Here p ω n) (s : F14.Side) : QS p ω h m n s (fun _ => 0) fun _ => 0 :=
  ⟨.const n 0, .const n 0, .inl (.of_forall fun _ => le_rfl), .inl (.of_forall fun _ => le_rfl), fun t u W => (lw_top E hn s W 1).congr (.of_forall fun j => by ring),
    fun t u W => .inl (by filter_upwards [] with j; have : (0 : ℤ) ≤ lw p ω h m n s t u j := Int.natCast_nonneg _; omega)⟩

/-- The target is a reading. -/
theorem seen_tgt (H : Parent p ω h m n₁ n) : K0 p ω h m n fun j => targetAt (p.finite j ω) n := by
  have C := cls0 E n
  obtain ⟨q, hq⟩ := tgt_eq E H.here.2
  exact C.congr (C.sub (C.addc (C.add (.source n) (.low .start .start)) 1) (up_of H ((H.rim E.site.ready).zsmul q))) (hq.mono fun j hj => hj.symm)

/-- **Later cuts.** -/
theorem Side.move {t t' : MosaicTime} {s : F14.Side} (A : Side p ω h m S ε n t s) (hl : Live p ω h m n t') (W : Wn p ω h m n t t') : Side p ω h m S ε n t' s := by
  obtain ⟨lo, hi, K, q, hK, e⟩ := A
  refine ⟨lo, _, K, q.move E (hl.mono fun _ ⟨c, _, h, _⟩ => ⟨c, h⟩) W, hK, ?_⟩
  filter_upwards [e, hl, W.le] with j ⟨z, h1, h2, h3⟩ ⟨c, w, h4, h5, h6⟩ h7
  refine ⟨w, h6, old_state h4 h7 h1 h6 h2, fun k d => ?_⟩
  rw [ext_later h4 h5 h7 h1 h6 h2, h3, lt_min_iff]
  constructor
  · rintro ⟨⟨a, b, c⟩, d⟩; exact ⟨a, ⟨b, d⟩, c⟩
  · rintro ⟨a, ⟨b, d⟩, c⟩; exact ⟨⟨a, b, c⟩, d⟩

/-- **From the rim to the two sides at the start**, if the source is the slot 0. -/
theorem Strip.start (H : Parent p ω h m n₁ n) (A : Strip p ω h m S ε n₁ n) (h0 : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) (s : F14.Side) : Side p ω h m S ε n .start s := by
  obtain ⟨lo, hi, K, q, hK, e⟩ := A
  have C := cls0 E n
  have kK : K0 p ω h m n fun j => K j + ε * targetAt (p.finite j ω) n := C.add (up_of H hK) ((seen_tgt E H).zsmul ε)
  have Q := q.start E H (ε := 0) (.inl rfl)
  cases s with
  | right =>
    refine ⟨_, _, _, Q.1, kK, ?_⟩
    filter_upwards [e, h0] with j ⟨c, h1, h2, h3, h4⟩ h5
    obtain ⟨z, R, hd⟩ := rim_of h1 h2
    refine ⟨z, R.state, hd ▸ h3, fun k d => ?_⟩
    have a1 := R.per
    have a2 := R.target
    have a3 := R.tgt
    rw [(ext_start R k d).1, h4, h4]
    simp only [lw, P1680.start_side, dir, max_le_iff, lt_min_iff]
    have a4 := R.len
    have b1 : ∀ {x : ℤ}, (Rel c.disk.boundary (S j) x d) → 0 ≤ x := fun h => (rel_nonneg h).1
    constructor
    · rintro (⟨⟨⟨b, b', b''⟩, c1⟩, c2⟩ | ⟨⟨b, c1⟩, c2⟩)
      · exact ⟨⟨by omega, c1⟩, ⟨by omega, c2⟩, by rw [b'']; ring⟩
      · have := b1 ((h4 _ _).2 b); omega
    · rintro ⟨⟨b, c1⟩, ⟨b', c2⟩, b''⟩
      exact .inl ⟨⟨⟨by omega, by omega, by rw [b'']; ring⟩, c1⟩, c2⟩
  | left =>
    refine ⟨_, _, _, Q.2, kK, ?_⟩
    filter_upwards [e, h0] with j ⟨c, h1, h2, h3, h4⟩ h5
    obtain ⟨z, R, hd⟩ := rim_of h1 h2
    refine ⟨z, R.state, hd ▸ h3, fun k d => ?_⟩
    have a1 := R.per
    have a2 := R.target
    have a3 := R.tgt
    rw [(ext_start R k d).2, h4, h4]
    simp only [lw, P1680.start_side, dir, max_le_iff, lt_min_iff]
    have a4 := R.len
    have b1 : ∀ {x : ℤ}, (Rel c.disk.boundary (S j) x d) → x < c.disk.boundary.length := fun h => (rel_nonneg h).2
    constructor
    · rintro (⟨⟨⟨b, b', b''⟩, c1⟩, c2⟩ | ⟨⟨b, c1⟩, c2⟩)
      · exact ⟨⟨by omega, c1⟩, ⟨by omega, c2⟩, by rw [b'']; ring⟩
      · have := b1 ((h4 _ _).2 b); omega
    · rintro ⟨⟨b, c1⟩, ⟨b', c2⟩, b''⟩
      exact .inl ⟨⟨⟨by omega, by omega, by rw [b'']; ring⟩, c1⟩, c2⟩

/-- **To the rim of a child** which is cut off from the side s. -/
theorem Side.child {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) {s : F14.Side} (A : Side p ω h m S ε n (.beforeJump i) s)
    (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e) (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hs : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ k, e.step = .bridge s k) : Parent p ω h m n n' ∧ Strip p ω h m S ε n n' := by
  have H : Parent p ω h m n n' := ⟨i, r, hr, ha, hj, by
    filter_upwards [hb, hs] with j ⟨z, e, h1⟩ h9
    obtain ⟨k, h3⟩ := h9 z e h1.1
    exact ⟨z, e, s, k, h1, h3⟩⟩
  refine ⟨H, ?_⟩
  obtain ⟨lo, hi, K, Q, hK, ev⟩ := A
  have C := cls0 E n
  have hd := born_designated E.env.set.ready hb
  have cb : IsCut h n (.beforeJump i) := .before hr ha hj
  have ca : IsCut h n (.afterJump i) := .after hr ha hj
  have num : ∀ᶠ j in atTop, ∃ z e c' q, mosaicCaller (p.finite j ω) n' = some c' ∧ 0 < (mosaicTrace (p.finite j ω) n').length ∧ c'.disk = e.child ∧ IsPeelEvent (p.finite j ω).2.1 z e ∧ e.step = .bridge s q ∧
      OldBoundary (Lb (S j)) e.child ∧ (∀ k d, Ext z.frame s (S j) k d ↔ lo j ≤ k ∧ k < hi j ∧ d = K j + ε * dir s * k) ∧ q + 2 ≤ (z.frame.sideList s).length ∧
      rimLen (p.finite j ω) n' = q ∧ lw p ω h m n s (.beforeJump i) (.beforeJump i) j = (z.frame.sideList s).length ∧
      lw p ω h m n s (.afterJump i) (.afterJump i) j + 2 + q = (z.frame.sideList s).length := by
    filter_upwards [hb, hl, hs, hd, ev] with j ⟨z, e, h1, c, h2, h3⟩ h4 h9 h10 h5
    obtain ⟨h6, h7⟩ := (AtS.iff h1.1).1 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    obtain ⟨q, hq⟩ := h9 z e h1
    obtain ⟨-, k1, -⟩ := bridge_eats h2 (List.length_pos_of_mem (List.mem_of_getElem? h1.2)) h1.1 h1.2 hq
    obtain ⟨-, -, -, -, -, k2⟩ := step_data h2 h1.2
    have hD : (detachedCaller (p.finite j ω).2.1 c e).disk = e.child := P505.detachedCaller_disk _ _ _
    refine ⟨z, e, _, q, h3, h4, hD, hpe, hq, (old_child h2 h1.1 h1.2 h6).1, h7, by omega, ?_, ?_, ?_⟩
    · rw [rimLen_eq h3, hD, (step_lengths h1.1 h1.2).1 s q hq]
    · simp only [lw, lowAt]; rw [low_self, sideLen_eq h1.1]
    · simp only [lw, lowAt]; rw [low_self, after_eq h10, sideLen_eq k2]; exact_mod_cast k1
  have e : ∀ᶠ j in atTop, rimLen (p.finite j ω) n' = lw p ω h m n s (.beforeJump i) (.beforeJump i) j - lw p ω h m n s (.afterJump i) (.afterJump i) j - 2 :=
    num.mono fun j ⟨_, _, _, _, _, _, _, _, _, _, _, _, h1, h2, h3⟩ => by omega
  have Q' := Q.child E H.here.2 H cb ca e
  have kb : K0 p ω h m n fun j => lw p ω h m n s (.beforeJump i) (.beforeJump i) j := .low cb cb
  cases s with
  | left =>
    refine ⟨_, _, fun j => K j - ε * lw p ω h m n .left (.beforeJump i) (.beforeJump i) j, Q'.1, C.sub hK (kb.zsmul ε), ?_⟩
    filter_upwards [num] with j ⟨z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨c', h1, h2, h3 ▸ h6, fun k d => ?_⟩
    have := ext_child h4 h5 h8 (S j) k d
    dsimp only at this
    rw [h3, this, h7, h9, h10]
    simp only [dir, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨⟨b, b', b''⟩, c1⟩, c2⟩; exact ⟨⟨by omega, c1⟩, ⟨by omega, c2⟩, by rw [b'']; ring⟩
    · rintro ⟨⟨b, c1⟩, ⟨b', c2⟩, b''⟩; exact ⟨⟨⟨by omega, by omega, by rw [b'']; ring⟩, c1⟩, c2⟩
  | right =>
    refine ⟨_, _, fun j => K j + ε * (lw p ω h m n .right (.beforeJump i) (.beforeJump i) j - rimLen (p.finite j ω) n' + 1), Q'.2,
      C.add hK (Seen.zsmul (C.addc (C.sub kb (H.rim E.site.ready)) 1) ε), ?_⟩
    filter_upwards [num] with j ⟨z, e, c', q, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    refine ⟨c', h1, h2, h3 ▸ h6, fun k d => ?_⟩
    have := ext_child h4 h5 h8 (S j) k d
    dsimp only at this
    rw [h3, this, h7, h9, h10]
    simp only [dir, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨⟨b, b', b''⟩, c1⟩, c2⟩; exact ⟨⟨by omega, c1⟩, ⟨by omega, c2⟩, by rw [b'']; ring⟩
    · rintro ⟨⟨b, c1⟩, ⟨b', c2⟩, b''⟩; exact ⟨⟨⟨by omega, by omega, by rw [b'']; ring⟩, c1⟩, c2⟩

/-- **To a named child** which is born later. -/
theorem Side.kid {t : MosaicTime} (ht : IsCut h n t) (A : ∀ s, Side p ω h m S ε n t s) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a)
    (hu : Under (P873.child n s) r0.address) (ho : ∀ᶠ j in atTop, stp p ω h m n t j ≤ birthStep (p.finite j ω) n s) : Track p ω h m S ε (P873.child n s) := by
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
  have hb' := born.mono fun j ⟨z, e, h1, _⟩ => (⟨z, e, h1⟩ : ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n (P873.child n s) i z e)
  have hl : Live p ω h m n (.beforeJump i) := by
    filter_upwards [born] with j ⟨z, e, ⟨⟨h1, h2⟩, c, h3, _⟩, _⟩
    exact ⟨c, z, h3, List.length_pos_of_mem (List.mem_of_getElem? h2), h1⟩
  have B : ∀ s, Side p ω h m S ε n (.beforeJump i) s := fun s => (A s).move E hl ⟨ht, .before hi ha hjmp, by filter_upwards [ho, hb] with j a b; rwa [b]⟩
  by_cases hk : P1514.OfKind true s
  · refine .inr ?_
    obtain ⟨lo, hi, K, -, -, ev⟩ := B .left
    filter_upwards [born, ev] with j ⟨z, e, ⟨h1, c, h2, h3⟩, h4⟩ h5
    have h6 := ((AtS.iff h1.1).1 h5).1
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    obtain ⟨s', runs, hs⟩ := h4.2 hk
    have key : ∀ v ∈ Lb (S j), v ∉ (detachedCaller (p.finite j ω).2.1 c e).disk.boundary := fun v q1 q2 => by
      rw [P505.detachedCaller_disk] at q2
      exact face_child_new hpe h6 hs v q2 q1
    exact ⟨⟨_, h3, by rw [P505.detachedCaller_disk]; exact (old_child h2 h1.1 h1.2 h6).1, fun v q1 q2 => (key v q1 q2).elim⟩, fun c' h7 _ => by cases h3.symm.trans h7; exact key⟩
  · have hbr : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k := by
      filter_upwards [born] with j ⟨z, e, ⟨h1, c, h3, _⟩, h2⟩
      cases hs : e.step with
      | face a b => exact (hk (h2.1 ⟨a, b, hs⟩)).elim
      | bridge a b => exact ⟨c, z, e, a, b, h3, h1, hs⟩
    obtain ⟨s', hs'⟩ := bridge_side E.env.set hi ha hjmp hbr (hd.mono fun j hj => by simp [hj])
    exact .inl ⟨n, (B s').child E hi ha hjmp hb' ((trace_pos E.env (named_of_occurs hoc)).mono fun j ⟨_, _, h1⟩ => h1) hs'⟩

theorem Track.kid (A : Track p ω h m S ε n) {s j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a)
    (hu : Under (P873.child n s) r0.address) : Track p ω h m S ε (P873.child n s) := by
  have hoc : Occurs (mosaicRequests h) (P873.child n s) := (occurs_of hj h0).up hu
  have pos := trace_pos E.env (named_of_occurs hoc)
  have held : (∀ᶠ j in atTop, Held (p.finite j ω) (S j) n) → Track p ω h m S ε (P873.child n s) := fun k => .inr (by
    filter_upwards [k, pos] with j k ⟨d, hd, _⟩
    exact ⟨(k.kid hd).1, fun c hc hf => (k.kid hc).2 hf⟩)
  rcases A with ⟨n₁, H, A⟩ | A
  · have free : (∀ᶠ j in atTop, sourceAt (p.finite j ω) n ≠ 0) → Track p ω h m S ε (P873.child n s) := fun k => held (by
      obtain ⟨lo, hi, K, -, -, ev⟩ := A
      filter_upwards [k, ev] with j k ⟨c, h1, h2, h3, _⟩
      refine .of_fresh h1 h3 ?_
      by_contra h4
      refine k ?_
      rw [sourceAt, h1, Option.map_some, Option.getD_some, (caller_kind h1).2 (by simpa using h4)]
      rfl)
    rcases E.tame n _ (.source n) with ⟨c, hc⟩ | ⟨c, hc, hl⟩
    · by_cases h1 : c = 0
      · exact Side.kid E .start (A.start E H (hc.mono fun j hj => hj.trans h1)) hj h0 hf hu (.of_forall fun j => Nat.zero_le _)
      · exact free (hc.mono fun j hj => by dsimp only at hj; rw [hj]; exact h1)
    · refine free ?_
      filter_upwards [hl.eventually_ne hc] with j h1 h2
      rw [h2] at h1; simp at h1
  · exact held (A.mono fun j hj => hj.1)

/-- **A fresh caller below** sees one arc, or nothing. -/
theorem Track.down {b : S12.Address} (hu : Under b n') (A : Track p ω h m S ε b) {j0 : ℕ} {r0 : MosaicRequest} (hj : (mosaicRequests h)[j0]? = some r0) (h0 : ¬ IsCentral r0) (hf : ∀ a, r0 ≠ .fresh a)
    (hr : Under n' r0.address) : Track p ω h m S ε n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    exact (ih (.head ⟨s, rfl⟩ hr)).kid E hj h0 hf hr

end CriticalFK.P2266
