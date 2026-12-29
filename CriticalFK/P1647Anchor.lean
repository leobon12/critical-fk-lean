import CriticalFK.P1647Track
import CriticalFK.P1647Fam
import CriticalFK.P1647Defs
import CriticalFK.P1645Places

/-! P1647: along the sequence of samples: the labels of a list `S j` on the slots of a caller at one cut (`Anch`) and on the rim of a caller (`RimOK`)
are finitely many arcs; this passes to later cuts and to children. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1647
open I01 S08 P799 P961 P965 P1645 P872

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ} {S : ℕ → List (ℕ × ℕ)}

/-- The readings at the caller `n`. -/
abbrev KK (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : ℕ → ℤ) : Prop :=
  Seen true (fun j => p.finite j ω) p.scale h m n y

/-- The step number of a time. -/
abbrev stp (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) (j : ℕ) : ℕ :=
  requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t

theorem cls (Z : Setting p ω h m) (n : S12.Address) : Cls (KK p ω h m n) :=
  ⟨fun c => .const n c, fun a b => .sub a b, fun a b => .congr a b, fun a => (Z.tame n _ a).sharp Z.ready.base.scale⟩

theorem Arcs3.mono {K K' : (ℕ → ℤ) → Prop} {τ : ℤ} {R : ℕ → ℤ → ℤ → Prop} (H : Arcs3 K τ R) (hK : ∀ y, K y → K' y) : Arcs3 K' τ R := by
  obtain ⟨L, h1, h2⟩ := H
  exact ⟨L, fun a ha => ⟨hK _ (h1 a ha).1, hK _ (h1 a ha).2.1, hK _ (h1 a ha).2.2⟩, h2⟩

/-- `q` holds at the state of the caller `n` at the time `t`. -/
def AtS (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) (j : ℕ)
    (q : PeelState (ST1.representative (p.finite j ω).2.1.1.1) → Prop) : Prop :=
  ∃ z, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ q z

theorem AtS.iff {t : MosaicTime} {j : ℕ} {q} {z} (hz : mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z) :
    AtS p ω h m n t j q ↔ q z := by
  constructor
  · rintro ⟨w, hw, h⟩; cases hz.symm.trans hw; exact h
  · exact fun h => ⟨z, hz, h⟩

/-- The caller works at the time `t`. -/
def Live (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t : MosaicTime) : Prop :=
  ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z

/-- **The labels of `S j` on the slots of `n` at the time `t`** are arcs. -/
structure Anch (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  cut : IsCut h n t
  live : Live p ω h m n t
  old : ∀ᶠ j in atTop, AtS p ω h m n t j fun z => OldBoundary (Lb (S j)) z.disk
  side : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (KK p ω h m n) τ fun j k d => AtS p ω h m n t j fun z => Rel (z.frame.sideList s) (S j) k d
  act : ∀ (σ : ℤ) (y : ℕ → ℤ), (σ = 1 ∨ σ = -1) → KK p ω h m n y →
    Arcs3 (KK p ω h m n) σ fun j d b => AtS p ω h m n t j (fun z => Has (S j) z.frame.active d) ∧ b = y j
  tgt : ∀ (σ : ℤ) (y : ℕ → ℤ), (σ = 1 ∨ σ = -1) → KK p ω h m n y →
    Arcs3 (KK p ω h m n) σ fun j d b => AtS p ω h m n t j (fun z => Has (S j) z.frame.target d) ∧ b = y j

/-- The length of a side at a cut is a reading. -/
theorem seen_len {t : MosaicTime} (ht : IsCut h n t) (s : F14.Side) :
    KK p ω h m n fun j => (sideLen (p.finite j ω) n (stp p ω h m n t j) s : ℤ) :=
  (Seen.low (s := s) ht ht).congr (.of_forall fun j => by simp only [lowAt]; rw [low_self])

/-- **Later cuts.** -/
theorem Anch.move (Z : Setting p ω h m) {t t' : MosaicTime} (A : Anch p ω h m S n t) (ht : IsCut h n t') (hl : Live p ω h m n t')
    (tops : ∀ s, Fixed fun j => OldTop (p.finite j ω) (p.scale j) h m n t t' s)
    (ho : (∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n t' j) ∨ ∀ᶠ j in atTop, stp p ω h m n t j = stp p ω h m n t' j) :
    Anch p ω h m S n t' := by
  have C := cls Z n
  rcases ho with ho | ho
  · have both : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
        mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z ∧ mosaicState (p.finite j ω) n (stp p ω h m n t' j) = some w ∧
        stp p ω h m n t j < stp p ω h m n t' j ∧ OldBoundary (Lb (S j)) z.disk := by
      filter_upwards [A.live, hl, ho, A.old] with j ⟨c, z, h1, h2, h3⟩ ⟨c', w, _, _, h4⟩ h5 h6
      exact ⟨c, z, w, h1, h2, h3, h4, h5, (AtS.iff h3).1 h6⟩
    refine ⟨ht, hl, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
    · filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩
      exact ⟨w, h4, old_state h1 h5.le h3 h4 h6⟩
    · obtain ⟨τ, hτ, a⟩ := A.side s
      refine ⟨τ, hτ, (a.lt C (Seen.low (s := s) A.cut ht)).congr ?_⟩
      filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ k d
      rw [AtS.iff h3, AtS.iff h4, side_later h1 h2 h5.le h3 h4 h6]
      rfl
    · have one : ∀ s, Arcs3 (KK p ω h m n) σ fun j d b => OldTop (p.finite j ω) (p.scale j) h m n t t' s ∧
          AtS p ω h m n t j (fun z => Rel (z.frame.sideList s) (S j) (sideLen (p.finite j ω) n (stp p ω h m n t' j) s) d) ∧ b = y j := by
        intro s
        obtain ⟨q, hq⟩ := tops s
        obtain ⟨τ, hτ, a⟩ := A.side s
        by_cases h0 : q
        · refine (a.point C hσ hτ (seen_len ht s) hy).congr ?_
          filter_upwards [hq] with j hj d b
          simp only [hj, h0, true_and]
        · refine .none ?_
          filter_upwards [hq] with j hj d b h1
          exact h0 (hj ▸ h1.1)
      refine ((one .left).or (one .right)).congr ?_
      filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ d b
      have key : ∀ s, OldTop (p.finite j ω) (p.scale j) h m n t t' s ↔ (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active := by
        intro s
        constructor
        · rintro ⟨z', w', k1, k2, k3⟩
          cases h3.symm.trans k1; cases h4.symm.trans k2; exact k3
        · exact fun k => ⟨z, w, h3, h4, k⟩
      rw [AtS.iff h4, AtS.iff h3, AtS.iff h3, active_later h1 h2 h5 h3 h4 h6, key, key]
      constructor
      · rintro (⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩)
        · exact ⟨⟨_, k1, k2⟩, k3⟩
        · exact ⟨⟨_, k1, k2⟩, k3⟩
      · rintro ⟨⟨s | s, k1, k2⟩, k3⟩
        · exact .inl ⟨k1, k2, k3⟩
        · exact .inr ⟨k1, k2, k3⟩
    · refine (A.tgt σ y hσ hy).congr ?_
      filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ d b
      rw [AtS.iff h4, AtS.iff h3, target_later h1 h3 h4]
  · have key : ∀ᶠ j in atTop, ∀ q, AtS p ω h m n t j q ↔ AtS p ω h m n t' j q := by
      filter_upwards [ho] with j hj q
      unfold AtS; rw [hj]
    refine ⟨ht, hl, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
    · filter_upwards [A.old, key] with j h1 h2; exact (h2 _).1 h1
    · obtain ⟨τ, hτ, a⟩ := A.side s
      exact ⟨τ, hτ, a.congr (key.mono fun j hj k d => hj _)⟩
    · exact (A.act σ y hσ hy).congr (key.mono fun j hj k d => by rw [hj])
    · exact (A.tgt σ y hσ hy).congr (key.mono fun j hj k d => by rw [hj])

/-- **The labels of `S j` on the rim of `n`** are arcs. -/
structure RimOK (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  live : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ OldBoundary (Lb (S j)) c.disk
  rim : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (KK p ω h m n) τ fun j k d => ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d

theorem RimOK.here (A : RimOK p ω h m S n) : Here p ω n := A.live.mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩

/-- **From the rim to the two sides at the start.** -/
theorem RimOK.anch (Z : Setting p ω h m) (A : RimOK p ω h m S n) : Anch p ω h m S n .start := by
  have C := cls Z n
  have hn := A.here
  have hT : KK p ω h m n fun j => targetAt (p.finite j ω) n := seen_target Z hn
  have hN : KK p ω h m n fun j => rimLen (p.finite j ω) n := seen_rim Z hn
  have hO : KK p ω h m n fun j => sourceAt (p.finite j ω) n := .source n
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      mosaicState (p.finite j ω) n (stp p ω h m n .start j) = some z ∧ Rim (p.finite j ω) n c.disk.boundary z ∧ z.disk = c.disk ∧
      OldBoundary (Lb (S j)) c.disk := by
    filter_upwards [A.live] with j ⟨c, h1, h2, h3⟩
    obtain ⟨z, R, h4⟩ := rim_of h1 h2
    exact ⟨c, z, h1, h2, R.state, R, h4, h3⟩
  obtain ⟨τ, hτ, a⟩ := A.rim
  have some_iff : ∀ {j : ℕ} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)} {k d : ℤ}, mosaicCaller (p.finite j ω) n = some c →
      ((∃ c, mosaicCaller (p.finite j ω) n = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel c.disk.boundary (S j) k d) := by
    intro j c k d hc
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩
  refine ⟨.start, both.mono fun j ⟨c, z, h1, h2, h3, _⟩ => ⟨c, z, h1, h2, h3⟩, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩
    exact ⟨z, h3, by dsimp only; rw [h4]; exact h5⟩
  · have base : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ ∃ u, KK p ω h m n u ∧ ∀ (j : ℕ) (k : ℤ), pos (targetAt (p.finite j ω) n) s k = u j + ρ * k := by
      cases s with
      | left => exact ⟨-1, .inr rfl, _, C.addc hT (-1), fun j k => by simp only [pos]; ring⟩
      | right => exact ⟨1, .inl rfl, _, C.addc hT 1, fun j k => by simp only [pos]; ring⟩
    obtain ⟨ρ, hρ, u, hu, e⟩ := base
    have hτρ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
    refine ⟨τ * ρ, hτρ, ((((a.move C hρ hτ hu).or ((a.move C hρ hτ (C.add hu hN)).or (a.move C hρ hτ (C.sub hu hN)))).ge C
      (C.const 0)).lt C (Seen.side n s)).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ k d
    rw [AtS.iff h3, R.start_side, some_iff h1, some_iff h1, some_iff h1, e]
    rw [show u j + rimLen (p.finite j ω) n + ρ * k = u j + ρ * k + rimLen (p.finite j ω) n by ring,
      show u j - rimLen (p.finite j ω) n + ρ * k = u j + ρ * k - rimLen (p.finite j ω) n by ring]
  · refine (a.point C hσ hτ hO hy).congr ?_
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ d b
    rw [AtS.iff h3, R.start_active, some_iff h1]
  · refine (a.point C hσ hτ hT hy).congr ?_
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ d b
    rw [AtS.iff h3, R.start_target, some_iff h1]

/-- The caller `n` meets no label of `S`. -/
theorem RimOK.none (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : RimOK p ω h m S n := by
  refine ⟨hl.mono fun j ⟨c, h1, h2, h3⟩ => ⟨c, h1, h2, fun a ha => (h3 _ ⟨a, rfl⟩ ha).elim⟩, 1, .inl rfl, .none ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h2, h3⟩ k d ⟨c', h4, q, v, e, _, _, h5, h6⟩
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

/-- **The side of a designated bridge settles.** -/
theorem bridge_side (Z : Setting p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hb : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k)
    (hd : ∀ᶠ j in atTop, (designatedStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n i).isSome) :
    ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ k, e.step = .bridge s k := by
  have C := cls Z n
  have key : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k ∧
      (s = .left ↔ sideLen (p.finite j ω) n (stp p ω h m n (.afterJump i) j) .left < sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) .left) := by
    filter_upwards [hb, hd] with j ⟨c, z, e, s, k, h0, ⟨h1, h2⟩, h3⟩ h4 z' e' ⟨h1', h2'⟩
    cases h1.symm.trans h1'; cases h2.symm.trans h2'
    refine ⟨s, k, h3, ?_⟩
    obtain ⟨-, k1, k2, -⟩ := bridge_eats h0 (List.length_pos_of_mem (List.mem_of_getElem? h2)) h1 h2 h3
    obtain ⟨-, -, -, -, -, h5⟩ := step_data h0 h2
    rw [stp, stp, after_eq h4, sideLen_eq h1, sideLen_eq h5]
    cases s with
    | left => simp only [true_iff]; omega
    | right => simp only [reduceCtorEq, false_iff, not_lt]; rw [k2 _ (by simp)]
  rcases C.le (seen_len (p := p) (ω := ω) (m := m) (.before hr ha hj) .left) (seen_len (.after hr ha hj) .left) with h1 | h1
  · refine ⟨.right, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    cases s with
    | right => exact ⟨k, h5⟩
    | left => exact absurd (h6.1 rfl) (by omega)
  · refine ⟨.left, ?_⟩
    filter_upwards [key, h1] with j h2 h3 z e h4
    obtain ⟨s, k, h5, h6⟩ := h2 z e h4
    obtain rfl := h6.2 (by omega)
    exact ⟨k, h5⟩

/-- **From a caller to the rim of a child.** -/
theorem Anch.child (Z : Setting p ω h m) {i : ℕ} {r : MosaicRequest} (hr : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (A : Anch p ω h m S n (.beforeJump i)) (hb : ∀ᶠ j in atTop, ∃ z e, BornAt (p.finite j ω) (p.scale j) h m n n' i z e)
    (hl : ∀ᶠ j in atTop, 0 < (mosaicTrace (p.finite j ω) n').length)
    (hk : (∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s runs, e.step = .face s runs) ∨
      ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ s k, e.step = .bridge s k) : RimOK p ω h m S n' := by
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
      IsPeelEvent (p.finite j ω).2.1 z e ∧ mosaicCaller (p.finite j ω) n' = some c' ∧ c'.disk = e.child ∧
      0 < (mosaicTrace (p.finite j ω) n').length ∧ OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child := by
    filter_upwards [hb, hl, A.old] with j ⟨z, e, h1, c, h2, h3⟩ h4 h5
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h4, h6, oldBoundary_sub h6 hf he⟩
  have hd := born_designated Z.ready hb
  rcases hk with hk | hk
  · refine .none ?_
    filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9
    obtain ⟨s, runs, hs⟩ := h9 z e h2
    refine ⟨c', h4, h6, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side Z hr ha hj (by
      filter_upwards [both, hk] with j ⟨c, z, e, c', h1, h2, _⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h2
      exact ⟨c, z, e, s, k, h1, h2, h3⟩) hd
    have C := cls Z n'
    have hn' : Here p ω n' := both.mono fun j ⟨_, _, _, c', _, _, _, h, _⟩ => ⟨c', h⟩
    have up : ∀ y, KK p ω h m n y → KK p ω h m n' y := fun y hy => .up hr ha hj hy (by
      filter_upwards [hb, hk] with j ⟨z, e, h1⟩ h9
      obtain ⟨s, k, h3⟩ := h9 z e h1.1
      exact ⟨z, e, s, k, h1, h3⟩)
    refine ⟨both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨c', h4, h6, h5 ▸ h8⟩, ?_⟩
    obtain ⟨τ, hτ, a⟩ := A.side s
    have hH := up _ (seen_len (p := p) (ω := ω) (m := m) (.before hr ha hj) s)
    have hN : KK p ω h m n' fun j => rimLen (p.finite j ω) n' := seen_rim Z hn'
    have hu : KK p ω h m n' fun j => start (sideLen (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s) (rimLen (p.finite j ω) n') s := by
      cases s with
      | left => exact C.addc hH (-1)
      | right => exact C.sub hH hN
    have hρ : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
    refine ⟨τ * dir s, by rcases hτ with rfl | rfl <;> rcases hρ with h | h <;> simp [h],
      (((a.mono up).move C hρ hτ hu).ge C (C.const 0)).lt C hN |>.congr ?_⟩
    filter_upwards [both, hs] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h6, h7, h8⟩ h9 k d
    obtain ⟨q, hq⟩ := h9 z e h2
    have h10 : rimLen (p.finite j ω) n' = q := by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
    rw [AtS.iff h2.1, h10, sideLen_eq h2.1, ← child_rel h3 hq]
    constructor
    · exact fun h => ⟨c', h4, by rwa [h5]⟩
    · rintro ⟨c'', h11, h12⟩; cases h4.symm.trans h11; rwa [h5] at h12

end CriticalFK.P1647
