import CriticalFK.P1981Env

/-! P1981. The text of `P1647Anchor` for a regular sequence of charts with changing marks: the labels of a list `S j` on the slots of a reader at
one cut (`Anch`) and on the rim of a caller (`RimOK`) are finitely many arcs; this passes to later cuts and to children. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1981
open I01 S08 P799 P961 P965 P1645 P872 P865 P1893
open P1647
open P1514 (birthStep)
open P1302 (callers childStep readsTarget)
open P1751 (requests)
open P873 (child)

variable {ch : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n n' : S12.Address} {S : ℕ → List (ℕ × ℕ)}

/-- `q` holds at the state of the caller `n` at the time `t`. -/
def AtS (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (n : S12.Address) (t : MosaicTime) (j : ℕ)
    (q : PeelState (ST1.representative (X j).2.1.1.1) → Prop) : Prop :=
  ∃ z, mosaicState (X j) n (stp ch Q M X n t j) = some z ∧ q z

theorem AtS.iff {t : MosaicTime} {j : ℕ} {q} {z} (hz : mosaicState (X j) n (stp ch Q M X n t j) = some z) :
    AtS ch Q M X n t j q ↔ q z := by
  constructor
  · rintro ⟨w, hw, h⟩; cases hz.symm.trans hw; exact h
  · exact fun h => ⟨z, hz, h⟩

/-- **The labels of `S j` on the slots of `n` at the time `t`** are arcs. -/
structure Anch (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) (t : MosaicTime) : Prop where
  rd : readsTarget ch n
  cut : IsCut ch.key.requests n t
  old : ∀ᶠ j in atTop, AtS ch Q M X n t j fun z => OldBoundary (Lb (S j)) z.disk
  side : ∀ s : F14.Side, ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (KK ch Q M X n) τ fun j k d => AtS ch Q M X n t j fun z => Rel (z.frame.sideList s) (S j) k d
  act : ∀ (σ : ℤ) (y : ℕ → ℤ), (σ = 1 ∨ σ = -1) → KK ch Q M X n y →
    Arcs3 (KK ch Q M X n) σ fun j d b => AtS ch Q M X n t j (fun z => Has (S j) z.frame.active d) ∧ b = y j
  tgt : ∀ (σ : ℤ) (y : ℕ → ℤ), (σ = 1 ∨ σ = -1) → KK ch Q M X n y →
    Arcs3 (KK ch Q M X n) σ fun j d b => AtS ch Q M X n t j (fun z => Has (S j) z.frame.target d) ∧ b = y j

/-- **Later cuts.** -/
theorem Anch.move (E : Env ch Q M X) {t t' : MosaicTime} (A : Anch ch Q M X S n t) (ht : IsCut ch.key.requests n t')
    (ho : (∀ j, stp ch Q M X n t j < stp ch Q M X n t' j) ∨ ∀ j, stp ch Q M X n t j = stp ch Q M X n t' j) :
    Anch ch Q M X S n t' := by
  have C := cls E (reads_mem A.rd)
  have tops : ∀ s, Fixed fun j => OldTop (X j) (Q j) ch.key.requests (M j) n t t' s := fun s => E.firm.tops n A.rd t t' s A.cut ht
  rcases ho with ho | ho
  · have both : ∀ᶠ j in atTop, ∃ c z w, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧
        mosaicState (X j) n (stp ch Q M X n t j) = some z ∧ mosaicState (X j) n (stp ch Q M X n t' j) = some w ∧
        stp ch Q M X n t j < stp ch Q M X n t' j ∧ OldBoundary (Lb (S j)) z.disk := by
      filter_upwards [A.old] with j h6
      have h5 := ho j
      obtain ⟨c, z, h1, h2, h3⟩ := live E A.rd A.cut j
      obtain ⟨c', w, _, _, h4⟩ := live E A.rd ht j
      exact ⟨c, z, w, h1, h2, h3, h4, h5, (AtS.iff h3).1 h6⟩
    refine ⟨A.rd, ht, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
    · filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩
      exact ⟨w, h4, old_state h1 h5.le h3 h4 h6⟩
    · obtain ⟨τ, hτ, a⟩ := A.side s
      refine ⟨τ, hτ, (a.lt C (seen_low A.rd A.cut ht s)).congr ?_⟩
      filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ k d
      rw [AtS.iff h3, AtS.iff h4, side_later h1 h2 h5.le h3 h4 h6]
    · have one : ∀ s, Arcs3 (KK ch Q M X n) σ fun j d b => OldTop (X j) (Q j) ch.key.requests (M j) n t t' s ∧
          AtS ch Q M X n t j (fun z => Rel (z.frame.sideList s) (S j) (sideLen (X j) n (stp ch Q M X n t' j) s) d) ∧ b = y j := by
        intro s
        obtain ⟨q, hq⟩ := tops s
        obtain ⟨τ, hτ, a⟩ := A.side s
        by_cases h0 : q
        · refine (a.point C hσ hτ (seen_len A.rd ht s) hy).congr ?_
          filter_upwards [hq] with j hj d b
          simp only [hj, h0, true_and]
        · refine .none ?_
          filter_upwards [hq] with j hj d b h1
          exact h0 (hj ▸ h1.1)
      refine ((one .left).or (one .right)).congr ?_
      filter_upwards [both] with j ⟨c, z, w, h1, h2, h3, h4, h5, h6⟩ d b
      have key : ∀ s, OldTop (X j) (Q j) ch.key.requests (M j) n t t' s ↔ (z.frame.sideList s)[(w.frame.sideList s).length]? = some w.frame.active := by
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
  · have key : ∀ᶠ j in atTop, ∀ q, AtS ch Q M X n t j q ↔ AtS ch Q M X n t' j q := by
      refine .of_forall fun j q => ?_
      unfold AtS; rw [ho j]
    refine ⟨A.rd, ht, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
    · filter_upwards [A.old, key] with j h1 h2; exact (h2 _).1 h1
    · obtain ⟨τ, hτ, a⟩ := A.side s
      exact ⟨τ, hτ, a.congr (key.mono fun j hj k d => hj _)⟩
    · exact (A.act σ y hσ hy).congr (key.mono fun j hj k d => by rw [hj])
    · exact (A.tgt σ y hσ hy).congr (key.mono fun j hj k d => by rw [hj])

/-- **The labels of `S j` on the rim of `n`** are arcs. -/
structure RimOK (ch : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (S : ℕ → List (ℕ × ℕ)) (n : S12.Address) : Prop where
  mem : n ∈ callers ch
  old : ∀ᶠ j in atTop, ∃ c, mosaicCaller (X j) n = some c ∧ OldBoundary (Lb (S j)) c.disk
  rim : ∃ τ : ℤ, (τ = 1 ∨ τ = -1) ∧ Arcs3 (KK ch Q M X n) τ fun j k d => ∃ c, mosaicCaller (X j) n = some c ∧ Rel c.disk.boundary (S j) k d

/-- **From the rim to the two sides at the start.** -/
theorem RimOK.anch (E : Env ch Q M X) (A : RimOK ch Q M X S n) (hr : readsTarget ch n) : Anch ch Q M X S n .start := by
  have C := cls E A.mem
  have hT : KK ch Q M X n fun j => targetAt (X j) n := seen_target E hr
  have hN : KK ch Q M X n fun j => rimLen (X j) n := .rim n
  have hO : KK ch Q M X n fun j => sourceAt (X j) n := .source hr
  have both : ∀ᶠ j in atTop, ∃ c z, mosaicCaller (X j) n = some c ∧ 0 < (mosaicTrace (X j) n).length ∧
      mosaicState (X j) n (stp ch Q M X n .start j) = some z ∧ Rim (X j) n c.disk.boundary z ∧ z.disk = c.disk ∧
      OldBoundary (Lb (S j)) c.disk := by
    filter_upwards [A.old] with j ⟨c, h1, h3⟩
    obtain ⟨c', z, h1', h2, h5, R, h4⟩ := rim_at E hr j
    cases h1.symm.trans h1'
    exact ⟨c, z, h1, h2, R.state, R, h4, h3⟩
  obtain ⟨τ, hτ, a⟩ := A.rim
  have some_iff : ∀ {j : ℕ} {c : FanCaller (ST1.representative (X j).2.1.1.1)} {k d : ℤ}, mosaicCaller (X j) n = some c →
      ((∃ c, mosaicCaller (X j) n = some c ∧ Rel c.disk.boundary (S j) k d) ↔ Rel c.disk.boundary (S j) k d) := by
    intro j c k d hc
    constructor
    · rintro ⟨c', h1, h2⟩; cases hc.symm.trans h1; exact h2
    · exact fun h2 => ⟨c, hc, h2⟩
  refine ⟨hr, .start, ?_, fun s => ?_, fun σ y hσ hy => ?_, fun σ y hσ hy => ?_⟩
  · filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩
    exact ⟨z, h3, by dsimp only; rw [h4]; exact h5⟩
  · have base : ∃ ρ : ℤ, (ρ = 1 ∨ ρ = -1) ∧ ∃ u, KK ch Q M X n u ∧ ∀ (j : ℕ) (k : ℤ), pos (targetAt (X j) n) s k = u j + ρ * k := by
      cases s with
      | left => exact ⟨-1, .inr rfl, _, C.addc hT (-1), fun j k => by simp only [pos]; ring⟩
      | right => exact ⟨1, .inl rfl, _, C.addc hT 1, fun j k => by simp only [pos]; ring⟩
    obtain ⟨ρ, hρ, u, hu, e⟩ := base
    have hτρ : τ * ρ = 1 ∨ τ * ρ = -1 := by rcases hτ with rfl | rfl <;> rcases hρ with rfl | rfl <;> simp
    refine ⟨τ * ρ, hτρ, ((((a.move C hρ hτ hu).or ((a.move C hρ hτ (C.add hu hN)).or (a.move C hρ hτ (C.sub hu hN)))).ge C
      (C.const 0)).lt C (seen_len hr .start s)).congr ?_⟩
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ k d
    rw [AtS.iff h3, R.start_side, some_iff h1, some_iff h1, some_iff h1, e]
    rw [show u j + rimLen (X j) n + ρ * k = u j + ρ * k + rimLen (X j) n by ring,
      show u j - rimLen (X j) n + ρ * k = u j + ρ * k - rimLen (X j) n by ring]
    rfl
  · refine (a.point C hσ hτ hO hy).congr ?_
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ d b
    rw [AtS.iff h3, R.start_active, some_iff h1]
  · refine (a.point C hσ hτ hT hy).congr ?_
    filter_upwards [both] with j ⟨c, z, h1, h2, h3, R, h4, h5⟩ d b
    rw [AtS.iff h3, R.start_target, some_iff h1]

/-- The caller `n` meets no label of `S`. -/
theorem RimOK.none (hn : n ∈ callers ch) (hl : ∀ᶠ j in atTop, ∃ c, mosaicCaller (X j) n = some c ∧
    ∀ d ∈ range c.disk.dart, sideNumber d ∉ Lb (S j)) : RimOK ch Q M X S n := by
  refine ⟨hn, hl.mono fun j ⟨c, h1, h3⟩ => ⟨c, h1, fun a ha => (h3 _ ⟨a, rfl⟩ ha).elim⟩, 1, .inl rfl, .none ?_⟩
  filter_upwards [hl] with j ⟨c, h1, h3⟩ k d ⟨c', h4, q, v, e, _, _, h5, h6⟩
  cases h1.symm.trans h4
  obtain ⟨d', h7, h8⟩ := slot_of (List.mem_of_getElem? h5)
  exact h3 d' h7 (h8 ▸ List.mem_map.2 ⟨_, h6, rfl⟩)

/-- The step after a designated jump. -/
theorem after_stp (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hr : (requests ch)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (j : ℕ) :
    stp ch Q M X n (.afterJump i) j = stp ch Q M X n (.beforeJump i) j + 1 := by
  subst ha
  obtain ⟨h1, h2, -⟩ := P1986.jump_stp (E.draft j) hr hj
  exact h2.trans (congrArg (· + 1) h1.symm)

/-- **The side of a designated bridge settles.** -/
theorem bridge_side (E : Env ch Q M X) {i : ℕ} {r : MosaicRequest} (hr : (requests ch)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
    (hb : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (X j) n = some c ∧ jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧ e.step = .bridge s k) :
    ∃ s : F14.Side, ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ∃ k, e.step = .bridge s k := by
  have rd : readsTarget ch n := ha ▸ reads_jump hr hj
  have C := cls E (reads_mem rd)
  have key : ∀ᶠ j in atTop, ∀ z e, jumpAt (X j) (Q j) ch.key.requests (M j) n i z e → ∃ s k, e.step = .bridge s k ∧
      (s = .left ↔ sideLen (X j) n (stp ch Q M X n (.afterJump i) j) .left < sideLen (X j) n (stp ch Q M X n (.beforeJump i) j) .left) := by
    filter_upwards [hb] with j ⟨c, z, e, s, k, h0, ⟨h1, h2⟩, h3⟩ z' e' ⟨h1', h2'⟩
    cases h1.symm.trans h1'; cases h2.symm.trans h2'
    refine ⟨s, k, h3, ?_⟩
    obtain ⟨-, k1, k2, -⟩ := bridge_eats h0 (List.length_pos_of_mem (List.mem_of_getElem? h2)) h1 h2 h3
    obtain ⟨-, -, -, -, -, h5⟩ := step_data h0 h2
    rw [after_stp E hr ha hj, sideLen_eq h1, sideLen_eq h5]
    cases s with
    | left => simp only [true_iff]; omega
    | right => simp only [reduceCtorEq, false_iff, not_lt]; rw [k2 _ (by simp)]
  rcases C.le (seen_len (ch := ch) (Q := Q) (M := M) (X := X) rd (.before hr ha hj) .left) (seen_len rd (.after hr ha hj) .left) with h1 | h1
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
theorem Anch.kid (E : Env ch Q M X) {s0 i : ℕ} {r : MosaicRequest} (hs0 : child n s0 ∈ callers ch) (K : ∀ j, Kid ch (Q j) (M j) (X j) n s0 i r)
    (A : Anch ch Q M X S n (.beforeJump i)) : RimOK ch Q M X S (child n s0) := by
  have hr := (K 0).get
  have ha := (K 0).addr
  have hj := (K 0).jump
  have both : ∀ᶠ j in atTop, ∃ c z e c', mosaicCaller (X j) n = some c ∧ jumpAt (X j) (Q j) ch.key.requests (M j) n i z e ∧
      IsPeelEvent (X j).2.1 z e ∧ mosaicCaller (X j) (child n s0) = some c' ∧ c'.disk = e.child ∧
      OldBoundary (Lb (S j)) z.disk ∧ OldBoundary (Lb (S j)) e.child ∧
      (if P1923.isUp r then ∃ s runs, e.step = .face s runs else ∃ s k, e.step = .bridge s k) := by
    filter_upwards [A.old] with j h5
    obtain ⟨z, e, ⟨h1, c, h2, h3⟩, h9⟩ := (K j).born
    obtain ⟨z', hz', hpe, -⟩ := step_data h2 h1.2
    cases h1.1.symm.trans hz'
    have h6 := (AtS.iff h1.1).1 h5
    obtain ⟨f, hf, he⟩ := (P659.event_sub hpe).1
    exact ⟨c, z, e, _, h2, h1, hpe, h3, P505.detachedCaller_disk _ _ _, h6, oldBoundary_sub h6 hf he, h9⟩
  by_cases hk : P1923.isUp r = true
  · refine .none hs0 ?_
    filter_upwards [both] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h7, h8, h9⟩
    rw [ite_eq_left hk] at h9
    obtain ⟨s, runs, hs⟩ := h9
    refine ⟨c', h4, fun d hd hm => ?_⟩
    rw [h5] at hd
    exact face_child_new h3 h7 hs _ (old_mem h8 hm ⟨d, hd, rfl⟩) hm
  · obtain ⟨s, hs⟩ := bridge_side E hr ha hj (by
      filter_upwards [both] with j ⟨c, z, e, c', h1, h2, _, _, _, _, _, h9⟩
      rw [ite_eq_right hk] at h9
      obtain ⟨s, k, h3⟩ := h9
      exact ⟨c, z, e, s, k, h1, h2, h3⟩)
    have C := cls E hs0
    have up : ∀ y, KK ch Q M X n y → KK ch Q M X (child n s0) y := fun y hy => .up (i := i) hy (.of_forall fun j => by
      obtain ⟨z, e, h1, h9⟩ := (K j).born
      rw [ite_eq_right hk] at h9
      obtain ⟨s, k, h3⟩ := h9
      exact ⟨z, e, s, k, h1, h3⟩)
    refine ⟨hs0, both.mono fun j ⟨c, z, e, c', h1, h2, h3, h4, h5, h7, h8, _⟩ => ⟨c', h4, h5 ▸ h8⟩, ?_⟩
    obtain ⟨τ, hτ, a⟩ := A.side s
    have hH := up _ (seen_len (ch := ch) (Q := Q) (M := M) (X := X) A.rd (.before hr ha hj) s)
    have hN : KK ch Q M X (child n s0) fun j => rimLen (X j) (child n s0) := .rim _
    have hu : KK ch Q M X (child n s0) fun j => start (sideLen (X j) n (stp ch Q M X n (.beforeJump i) j) s) (rimLen (X j) (child n s0)) s := by
      cases s with
      | left => exact C.addc hH (-1)
      | right => exact C.sub hH hN
    have hρ : dir s = 1 ∨ dir s = -1 := by cases s <;> simp [dir]
    refine ⟨τ * dir s, by rcases hτ with rfl | rfl <;> rcases hρ with h | h <;> simp [h],
      (((a.mono up).move C hρ hτ hu).ge C (C.const 0)).lt C hN |>.congr ?_⟩
    filter_upwards [both, hs] with j ⟨c, z, e, c', h1, h2, h3, h4, h5, h7, h8, _⟩ h9 k d
    obtain ⟨q, hq⟩ := h9 z e h2
    have h10 : rimLen (X j) (child n s0) = q := by rw [rimLen_eq h4, h5, (step_lengths h2.1 h2.2).1 s q hq]
    rw [AtS.iff h2.1, h10, sideLen_eq h2.1, ← child_rel h3 hq]
    constructor
    · exact fun h => ⟨c', h4, by rwa [h5]⟩
    · rintro ⟨c'', h11, h12⟩; cases h4.symm.trans h11; rwa [h5] at h12

/-- A line of children from a rim. -/
theorem RimOK.down (E : Env ch Q M X) {b : S12.Address} (hu : Under b n') (A : RimOK ch Q M X S b) (hn' : n' ∈ callers ch) : RimOK ch Q M X S n' := by
  induction hu with
  | refl => exact A
  | @tail v a _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    have hr := kid_reads (E.draft 0) hn'
    obtain ⟨i, r, K⟩ := kid E hn'
    have hc : IsCut ch.key.requests v (.beforeJump i) := .before (K 0).get (K 0).addr (K 0).jump
    refine Anch.kid E hn' K (((ih (reads_mem hr)).anch E hr).move E hc ?_)
    rcases order E (reads_mem hr) (t := .start) (u := .beforeJump i) .start hc with k | k | k
    · exact .inl k
    · exact .inr k
    · exact (Nat.not_lt_zero _ (k 0)).elim

end CriticalFK.P1981
