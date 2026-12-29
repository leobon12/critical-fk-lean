import CriticalFK.P2244Tight

/-! P2244: **the order of the pieces of one caller is read from the text.** At a good stage every piece which is not a terminal is followed by a piece which begins where it ends, by its text (`next_piece`),
and some piece begins at step 0 by its text (`zero_piece`). So the order of the first steps is the same at every realization (`order_all`). Normality of the code is not used. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2244
open S08 I01 S03 P873 P872 P865 P1514
open P866 (moves)

variable {x x₀ : PalmSample} {P P₀ : ℝ} {q : MosaicRequests} {m m₀ : MosaicMarks}

theorem kinds {r : MosaicRequest} (h : moves r = true) : (∃ t u, r = .sweep r.address t u) ∨ r.isJump = true ∨ ∃ t, r = .terminal r.address t := by
  cases r with
  | sweep a t u => exact .inl ⟨t, u, rfl⟩
  | terminal a t => exact .inr (.inr ⟨t, rfl⟩)
  | fresh => cases h
  | central => cases h
  | _ => exact .inr (.inl rfl)

theorem jump_moves {r : MosaicRequest} (h : r.isJump = true) : moves r = true := by cases r <;> first | rfl | cases h

theorem moves_free {r : MosaicRequest} (h : moves r = true) : ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a :=
  ⟨(by rintro ⟨_, _, rfl⟩; cases h), (by rintro a rfl; cases h)⟩

theorem jump_last (A : Fine x P q m) {i r} (hi : q[i]? = some r) (hj : r.isJump = true) : lastAt x P m q i = firstAt x P m q i + 1 := by
  rw [lastAt_eq hi, firstAt_eq hi]; exact (jump_first hj hi (A.valid i r hi)).2

theorem jump_cut (A : Fine x P q m) {k r} (hk : q[k]? = some r) (hj : r.isJump = true) :
    requestStep x P q m r.address (.beforeJump k) = firstAt x P m q k ∧ requestStep x P q m r.address (.afterJump k) = firstAt x P m q k + 1 := by
  have := (jump_step hk hj (A.valid k r hk)).1
  simp [requestStep, this]

/-- A piece which is not a terminal takes a step. -/
theorem grow (A : Fine x P q m) {i r} (hi : q[i]? = some r) (hr : moves r = true) (ht : ∀ t, r ≠ .terminal r.address t) : firstAt x P m q i < lastAt x P m q i := by
  rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
  · rw [h] at hi
    rw [lastAt_eq hi, firstAt_eq hi]
    exact (A.valid i _ hi).2.2.2.2.2.1
  · rw [jump_last A hi h]; exact Nat.lt_succ_self _
  · exact absurd h (ht t)

/-- Nothing comes after a terminal. -/
theorem term_last (A : Fine x P q m) {i j r n t} (hi : q[i]? = some r) (hj : q[j]? = some (.terminal n t)) (hr : moves r = true) (ha : r.address = n) (hne : i ≠ j) :
    lastAt x P m q i ≤ firstAt x P m q j ∧ ∀ t, r ≠ .terminal r.address t := by
  have hs := A.separate i r j _ hi hj hne
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  rw [lastAt_eq hi, firstAt_eq hj]
  cases r with
  | fresh => cases hr
  | central => cases hr
  | terminal a u => exact absurd ha hs
  | _ => exact ⟨hs ha, fun t h => by cases h⟩

/-- Two pieces of one caller: one after the other, or two jumps at one step. -/
theorem tri (A : Fine x P q m) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : moves r = true) (hs : moves s = true) (ha : r.address = s.address) (hne : i ≠ j) :
    lastAt x P m q i ≤ firstAt x P m q j ∨ lastAt x P m q j ≤ firstAt x P m q i ∨ (r.isJump = true ∧ s.isJump = true ∧ firstAt x P m q i = firstAt x P m q j) := by
  have h := A.separate i r j _ hi hj hne
  unfold MosaicPiece.Separate at h
  rw [request_eq, request_eq] at h
  rw [lastAt_eq hi, firstAt_eq hj, lastAt_eq hj, firstAt_eq hi]
  cases r <;> cases s <;> first
    | (cases hr; done)
    | (cases hs; done)
    | exact absurd ha h
    | exact .inl (h ha)
    | exact .inr (.inl (h ha.symm))
    | exact (h ha).imp_right (Or.imp_right fun h => ⟨h.1, h.2.1, h.2.2.1⟩)

/-- Everything at the good stage. -/
structure Good (x₀ : PalmSample) (P₀ : ℝ) (q : MosaicRequests) (m₀ : MosaicMarks) : Prop where
  adm : Adm x₀ P₀ q m₀
  sit : Sit x₀ P₀ q m₀
  tight : Tight x₀ P₀ q m₀
  distinct : P2123.Distinct m₀
  marks : MarksSeparate q m₀

/-- Two pieces with one first step are one piece, or two slices of one ring. -/
theorem Good.same_first (G : Good x₀ P₀ q m₀) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : moves r = true) (hs : moves s = true) (ha : r.address = s.address)
    (h : firstAt x₀ P₀ m₀ q i = firstAt x₀ P₀ m₀ q j) : i = j ∨ (isRing r = true ∧ isRing s = true) := by
  by_cases hne : i = j
  · exact .inl hne
  right
  have A := G.adm.toFine
  by_cases h1 : ∃ t, s = .terminal s.address t
  · obtain ⟨t, h1⟩ := h1
    rw [h1] at hj
    obtain ⟨k1, k2⟩ := term_last A hi hj hr ha hne
    have := grow A hi hr k2; omega
  by_cases h2 : ∃ t, r = .terminal r.address t
  · obtain ⟨t, h2⟩ := h2
    rw [h2] at hi
    obtain ⟨k1, k2⟩ := term_last A hj hi hs ha.symm (Ne.symm hne)
    have := grow A hj hs k2; omega
  have g1 := grow A hi hr fun t h => h2 ⟨t, h⟩
  have g2 := grow A hj hs fun t h => h1 ⟨t, h⟩
  rcases tri A hi hj hr hs ha hne with k | k | ⟨k1, k2, -⟩
  · omega
  · omega
  have mix : ∀ {i j a ε s}, q[i]? = some (.bridge a ε) → q[j]? = some s → isRing s = true → s.address = a → firstAt x₀ P₀ m₀ q i = firstAt x₀ P₀ m₀ q j → False := by
    intro i j a ε s hi hj hs ha hf
    obtain ⟨e, s1, j1, -, h1, -, h2⟩ := bridge_kind (A.valid i _ hi)
    obtain ⟨_, e', _, s2, runs, -, h3, -, -, -, h4, -⟩ := ring_read hs (A.valid j _ hj)
    rw [firstAt_eq hi, firstAt_eq hj] at hf
    rw [ha, ← hf, h2] at h3
    cases Option.some.inj h3
    rw [h1] at h4; cases h4
  by_cases r1 : isRing r = true <;> by_cases r2 : isRing s = true
  · exact ⟨r1, r2⟩
  · exfalso
    cases s with
    | bridge a ε => exact mix hj hi r1 ha h.symm
    | face => exact r2 rfl
    | chunk => exact r2 rfl
    | _ => cases k2
  · exfalso
    cases r with
    | bridge a ε => exact mix hi hj r2 ha.symm h
    | face => exact r1 rfl
    | chunk => exact r1 rfl
    | _ => cases k1
  · exfalso
    cases r with
    | bridge a ε =>
      cases s with
      | bridge b ε' =>
        obtain rfl : a = b := ha
        rw [firstAt_eq hi, firstAt_eq hj] at h
        exact bridges_apart G.sit hi hj h (G.adm.apart i _ j _ hi hj hne).1
      | face => exact r2 rfl
      | chunk => exact r2 rfl
      | _ => cases k2
    | face => exact r1 rfl
    | chunk => exact r1 rfl
    | _ => cases k1

/-- **One first step at the good stage, one first step everywhere.** -/
theorem Good.eq_all (G : Good x₀ P₀ q m₀) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : moves r = true) (hs : moves s = true) (ha : r.address = s.address)
    (h : firstAt x₀ P₀ m₀ q i = firstAt x₀ P₀ m₀ q j) (A : Adm x P q m) (hm : MarksSeparate q m) : firstAt x P m q i = firstAt x P m q j := by
  rcases G.same_first hi hj hr hs ha h with rfl | ⟨r1, r2⟩
  · rfl
  have h0 : j ∈ rings q s.address := mem_rings.2 ⟨s, hj, r2, rfl⟩
  have e := P2123.ring_code G.adm G.sit G.distinct G.marks A hm h0
  have h1 : i ∈ P2123.ringOf x₀ P₀ m₀ q s.address j := Finset.mem_filter.2 ⟨mem_rings.2 ⟨r, hi, r1, ha⟩, h⟩
  rw [← e] at h1
  exact (Finset.mem_filter.1 h1).2

/-- A piece which begins at the time t. -/
def Begins (r : MosaicRequest) (t : MosaicTime) : Prop := (∃ u, r = .sweep r.address t u) ∨ r = .terminal r.address t

theorem Begins.facts {r t} (h : Begins r t) : moves r = true ∧ r.isJump = false ∧ isRing r = false ∧ t ∈ r.times := by
  rcases h with ⟨u, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl, rfl, by simp [MosaicRequest.times]⟩

theorem Begins.read {i : ℕ} {r : MosaicRequest} {t : MosaicTime} (h : Begins r t) (hi : q[i]? = some r) : firstAt x P m q i = requestStep x P q m r.address t := by
  rw [firstAt_eq hi]
  rcases h with ⟨u, h⟩ | h <;> rw [h] <;> rfl

theorem Begins.valid {i : ℕ} {r : MosaicRequest} {t : MosaicTime} (A : Fine x P q m) (h : Begins r t) (hi : q[i]? = some r) : ValidTime x P q m r.address t := by
  rcases h with ⟨u, h⟩ | h
  · rw [h] at hi; have := (A.valid i _ hi).2.2.2.1; rw [h]; exact this
  · rw [h] at hi; have := (A.valid i _ hi).2.2.2.1; rw [h]; exact this

theorem begins_of {i r n l} (h : Covers x P m q i r n l) : ∃ t, Begins r t := by
  obtain ⟨-, ⟨⟨t, u, rfl⟩, -⟩ | ⟨⟨t, rfl⟩, -⟩⟩ := h
  · exact ⟨t, .inl ⟨u, rfl⟩⟩
  · exact ⟨t, .inr rfl⟩

/-- No piece begins, by its text, before a designated jump. -/
theorem Good.not_before (G : Good x₀ P₀ q m₀) {i : ℕ} {r : MosaicRequest} {k : ℕ} (hi : q[i]? = some r) (h : Begins r (.beforeJump k)) : False := by
  have A := G.adm.toFine
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((h.valid A hi).2.2 k (.inl rfl))
  obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
  have e := h.read (x := x₀) (P := P₀) (m := m₀) hi
  rw [← h3, (jump_cut A h1 h2).1] at e
  rcases G.same_first hi h1 h.facts.1 (jump_moves h2) h3.symm e with rfl | ⟨h4, -⟩
  · rw [Option.some.inj (h1.symm.trans hi), h.facts.2.1] at h2; cases h2
  · rw [h.facts.2.2.1] at h4; cases h4

/-- **The next piece begins, by its text, where the piece ends.** The end of a sweep is a mark here. -/
theorem Good.begin_all (G : Good x₀ P₀ q m₀) {i i' r r' t'} (hi : q[i]? = some r) (hi' : q[i']? = some r') (ha : r'.address = r.address) (hb : Begins r' t')
    (hr : r.isJump = true ∨ ∃ (t : MosaicTime) (lo hh : ℚ) (k : ℕ), r = .sweep r.address t (.mark lo hh k)) (h : firstAt x₀ P₀ m₀ q i' = lastAt x₀ P₀ m₀ q i)
    (A : Adm x P q m) (hm : MarksSeparate q m) : firstAt x P m q i' = lastAt x P m q i := by
  have A₀ := G.adm.toFine
  have mv : moves r = true := by rcases hr with h | ⟨_, _, _, _, h⟩; exacts [jump_moves h, by rw [h]; rfl]
  have g := grow A₀ hi mv (by rcases hr with h | ⟨_, _, _, _, h⟩ <;> intro t e <;> rw [e] at h <;> cases h)
  have hv := hb.valid A₀ hi'
  have e := hb.read (x := x₀) (P := P₀) (m := m₀) hi'
  have e' := hb.read (x := x) (P := P) (m := m) hi'
  cases t' with
  | start => simp only [requestStep] at e; omega
  | stop => exact absurd rfl hv.2.1
  | beforeJump k => exact (G.not_before hi' hb).elim
  | afterJump k =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hv.2.2 k (.inr rfl))
    obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
    rw [← h3, (jump_cut A₀ h1 h2).2] at e
    rw [← h3, (jump_cut A.toFine h1 h2).2] at e'
    rcases hr with hr | ⟨_, _, _, _, hr⟩
    · rw [jump_last A₀ hi hr] at h
      rw [e', jump_last A.toFine hi hr, G.eq_all h1 hi (jump_moves h2) mv (h3.trans ha) (by omega) A hm]
    · exfalso
      have hne : i ≠ k := by rintro rfl; rw [← Option.some.inj (hi.symm.trans h1), hr] at h2; cases h2
      have := jump_last A₀ h1 h2
      rcases tri A₀ hi h1 mv (jump_moves h2) (ha.symm.trans h3.symm) hne with k | k | ⟨k, -⟩
      · omega
      · omega
      · rw [hr] at k; cases k
  | mark lo hh k =>
    have hmem := hb.facts.2.2.2
    rcases hr with hr | ⟨t, lo', hh', k', hr⟩
    · exfalso
      rw [jump_last A₀ hi hr] at h
      exact ((G.tight.mark i' r' hi' _ hmem lo hh k rfl hv.1.2.1 (hv.1.1.trans hv.1.2.2.1.le)).1 i r hi hr ha.symm).2 (e.symm.trans h)
    · have hi2 := hi
      rw [hr] at hi2
      have hv2 := (A₀.valid i _ hi2).2.2.2.2.1
      have e2 : ∀ {x P m}, lastAt x P m q i = requestStep x P q m r.address (.mark lo' hh' k') := fun {x P m} => by rw [lastAt_eq hi2]; rfl
      have h5 : ⌊F05.peelingTime P₀ * mosaicTime m₀ (.mark lo hh k)⌋₊ = ⌊F05.peelingTime P₀ * mosaicTime m₀ (.mark lo' hh' k')⌋₊ := (e.symm.trans h).trans e2
      have c1 : Cut m₀ q (mosaicTime m₀ (.mark lo hh k)) := .inr (.inr ⟨r', List.mem_of_getElem? hi', _, hmem, rfl⟩)
      have m2 : MosaicTime.mark lo' hh' k' ∈ (MosaicRequest.sweep r.address t (.mark lo' hh' k')).times := by simp [MosaicRequest.times]
      have c2 : Cut m₀ q (mosaicTime m₀ (.mark lo' hh' k')) := .inr (.inr ⟨_, List.mem_of_getElem? hi2, _, m2, rfl⟩)
      have h6 : mosaicTime m₀ (.mark lo hh k) = mosaicTime m₀ (.mark lo' hh' k') := by
        rcases lt_trichotomy (mosaicTime m₀ (.mark lo hh k)) (mosaicTime m₀ (.mark lo' hh' k')) with h | h | h
        · have := G.tight.spread _ _ c1 c2 (hv.1.1.trans hv.1.2.2.1.le) h; omega
        · exact h
        · have := G.tight.spread _ _ c2 c1 (hv2.1.1.trans hv2.1.2.2.1.le) h; omega
      obtain rfl : k = k' := by
        by_contra hk
        exact G.distinct.ne _ _ _ _ _ _ hv.1.2.1 hv2.1.2.1 hk h6
      obtain ⟨rfl, rfl, -⟩ := G.marks i' i _ _ hi' hi2 lo hh lo' hh' k hmem m2
      rw [e', e2, ha]

/-- **After every piece which is not a terminal there is a piece which begins at its end**, at every realization. -/
theorem Good.next_piece (G : Good x₀ P₀ q m₀) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) (ht : ∀ t, r ≠ .terminal r.address t) :
    ∃ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' ∧ moves r' = true ∧ r'.address = r.address ∧
      ∀ x P m, Adm x P q m → MarksSeparate q m → firstAt x P m q i' = lastAt x P m q i := by
  have A₀ := G.adm.toFine
  obtain ⟨nc, nf⟩ := moves_free hr
  have ho := occurs_of hi nc
  have g := grow A₀ hi hr ht
  -- the end of a sweep: a designated jump by its text, or a mark
  have hk : (∃ t k, r = .sweep r.address t (.beforeJump k)) ∨ (r.isJump = true ∨ ∃ (t : MosaicTime) (lo hh : ℚ) (k : ℕ), r = .sweep r.address t (.mark lo hh k)) := by
    rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩
    · have hi2 := hi
      rw [h] at hi2
      have hv := (A₀.valid i _ hi2).2.2.2.2.1
      have e : lastAt x₀ P₀ m₀ q i = requestStep x₀ P₀ q m₀ r.address u := by rw [lastAt_eq hi2]; rfl
      cases u with
      | start => simp only [requestStep] at e; omega
      | stop => exact absurd rfl hv.2.1
      | mark lo hh k => exact .inr (.inr ⟨t, lo, hh, k, h⟩)
      | beforeJump k => exact .inl ⟨t, k, h⟩
      | afterJump k =>
        exfalso
        obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hv.2.2 k (.inr rfl))
        obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
        change rk.address = r.address at h3
        rw [← h3, (jump_cut A₀ h1 h2).2] at e
        have hne : i ≠ k := by rintro rfl; rw [← Option.some.inj (hi.symm.trans h1), h] at h2; cases h2
        have := jump_last A₀ h1 h2
        rcases tri A₀ hi h1 hr (jump_moves h2) h3.symm hne with k | k | ⟨k, -⟩
        · omega
        · omega
        · rw [h] at k; cases k
    · exact .inr (.inl h)
    · exact absurd h (ht t)
  rcases hk with ⟨t, k, h⟩ | hk
  · have hi2 := hi
    rw [h] at hi2
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 ((A₀.valid i _ hi2).2.2.2.2.1.2.2 k (.inl rfl))
    obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
    change rk.address = r.address at h3
    refine ⟨k, rk, h1, jump_moves h2, h3, fun x P m A _ => ?_⟩
    rw [lastAt_eq hi2, ← (jump_cut A.toFine h1 h2).1, h3]; rfl
  have hn := named_of_occurs ho
  have hw : P1514.Works q r.address i r := ⟨hi, rfl, by rcases kinds hr with ⟨t, u, h⟩ | h | ⟨t, h⟩; exacts [.inl (by rw [h]; rfl), .inr (.inl h), absurd h (ht t)]⟩
  obtain ⟨l, e, t, h1, he, htr, h2, h3⟩ := G.sit.flag _ hn (.last i) ⟨r, hw⟩
  simp only [val] at h1 h2 h3
  obtain ⟨cl, hcl⟩ := G.sit.caller hn
  -- the end is not a jump and not a birth
  have nojump : ∀ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' → r'.isJump = true → r'.address = r.address → firstAt x₀ P₀ m₀ q i' ≠ lastAt x₀ P₀ m₀ q i := by
    intro i' r' hi' hj' ha'
    rcases hk with hk | ⟨t, lo, hh, k, h⟩
    · rw [jump_last A₀ hi hk]; exact G.tight.jump i r hi i' r' hi' hk hj' ha'
    · have hi2 := hi
      rw [h] at hi2
      have hv := (A₀.valid i _ hi2).2.2.2.2.1
      rw [lastAt_eq hi2]
      exact ((G.tight.mark i _ hi2 (.mark lo hh k) (by simp [MosaicRequest.times]) lo hh k rfl hv.1.2.1 (hv.1.1.trans hv.1.2.2.1.le)).1 i' r' hi' hj' ha').1.symm
  have nobirth : ∀ s, Occurs q (child r.address s) → birthStep x₀ r.address s ≠ lastAt x₀ P₀ m₀ q i := by
    intro s hs
    rcases hk with hk | ⟨t, lo, hh, k, h⟩
    · rw [jump_last A₀ hi hk]; exact (G.tight.birth i r hi s hs).2 hk
    · have hi2 := hi
      rw [h] at hi2
      have hv := (A₀.valid i _ hi2).2.2.2.2.1
      rw [lastAt_eq hi2]
      exact (G.tight.mark i _ hi2 (.mark lo hh k) (by simp [MosaicRequest.times]) lo hh k rfl hv.1.2.1 (hv.1.1.trans hv.1.2.2.1.le)).2 s hs
  rcases who G.adm G.sit (births_of G.sit G.adm.unique) hn (child_at hcl he htr) with ⟨i', r', hC⟩ | ⟨s, hs, hb, -⟩ | ⟨a, s, i', r', hs, hu, hC⟩ | ⟨i', r', hi', ha', hj', hf', -⟩
  · have hle : firstAt x₀ P₀ m₀ q i' ≤ lastAt x₀ P₀ m₀ q i := by
      by_contra hlt
      have h4 : l < firstAt x₀ P₀ m₀ q i' := h2 (.first i') ⟨r', hC.works⟩ (not_le.1 hlt)
      obtain ⟨-, ⟨-, h5, -⟩ | ⟨-, h5⟩⟩ := hC <;> omega
    obtain ⟨t', hb⟩ := begins_of hC
    have hi' := hC.1
    have ha' := hC.address
    have hne : i ≠ i' := by
      rintro rfl
      obtain rfl := Option.some.inj (hi.symm.trans hi')
      obtain ⟨-, ⟨-, -, h5⟩ | ⟨⟨u, h5⟩, -⟩⟩ := hC
      · omega
      · exact ht u h5
    have heq : firstAt x₀ P₀ m₀ q i' = lastAt x₀ P₀ m₀ q i := by
      rcases tri A₀ hi hi' hr hb.facts.1 ha'.symm hne with k | k | ⟨-, k, -⟩
      · omega
      · obtain ⟨-, ⟨-, -, h5⟩ | ⟨⟨u, h5⟩, -⟩⟩ := hC
        · omega
        · rw [h5] at hi'
          have := (term_last A₀ hi hi' hr rfl hne).1
          omega
      · rw [hb.facts.2.1] at k; cases k
    exact ⟨i', r', hi', hb.facts.1, ha', fun x P m A hm => G.begin_all hi hi' ha' hb hk heq A hm⟩
  · exact absurd (h3 s hs hb) (nobirth s hs)
  · exact (P1648.not_covered G.adm G.sit hi nc nf hu hC).elim
  · have hle : firstAt x₀ P₀ m₀ q i' ≤ lastAt x₀ P₀ m₀ q i := by
      by_contra hlt
      have h4 : l < firstAt x₀ P₀ m₀ q i' := h2 (.first i') ⟨r', hi', ha', .inr (.inl hj')⟩ (not_le.1 hlt)
      omega
    exact absurd (by omega) (nojump i' r' hi' hj' ha')

/-- **Some piece of a caller which is worked on begins at step 0**, at every realization. -/
theorem Good.zero_piece (G : Good x₀ P₀ q m₀) {i : ℕ} {r : MosaicRequest} (hi : q[i]? = some r) (hr : moves r = true) :
    ∃ (i' : ℕ) (r' : MosaicRequest), q[i']? = some r' ∧ moves r' = true ∧ r'.address = r.address ∧ ∀ x P m, firstAt x P m q i' = 0 := by
  have A₀ := G.adm.toFine
  obtain ⟨nc, nf⟩ := moves_free hr
  have hn := named_of_occurs (occurs_of hi nc)
  obtain ⟨l, e, t, -, he, htr, h2, h3⟩ := G.sit.flag _ hn .zero trivial
  simp only [val] at h2 h3
  obtain ⟨cl, hcl⟩ := G.sit.caller hn
  rcases who G.adm G.sit (births_of G.sit G.adm.unique) hn (child_at hcl he htr) with ⟨i', r', hC⟩ | ⟨s, hs, hb, -⟩ | ⟨a, s, i', r', hs, hu, hC⟩ | ⟨i', r', hi', ha', hj', hf', -⟩
  · have h0 : firstAt x₀ P₀ m₀ q i' = 0 := by
      by_contra hlt
      have h4 : l < firstAt x₀ P₀ m₀ q i' := h2 (.first i') ⟨r', hC.works⟩ (Nat.pos_of_ne_zero hlt)
      obtain ⟨-, ⟨-, h5, -⟩ | ⟨-, h5⟩⟩ := hC <;> omega
    obtain ⟨t', hb⟩ := begins_of hC
    have hi' := hC.1
    have hv := hb.valid A₀ hi'
    have e := hb.read (x := x₀) (P := P₀) (m := m₀) hi'
    refine ⟨i', r', hi', hb.facts.1, hC.address, fun x P m => ?_⟩
    cases t' with
    | start => rw [hb.read hi']; rfl
    | stop => exact absurd rfl hv.2.1
    | beforeJump k => exact (G.not_before hi' hb).elim
    | afterJump k =>
      exfalso
      obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hv.2.2 k (.inr rfl))
      obtain ⟨rk, h1, h2, h3⟩ := P1683.designated_jump hl
      rw [← h3, (jump_cut A₀ h1 h2).2] at e
      omega
    | mark lo hh k =>
      exfalso
      have hp : 0 < mosaicTime m₀ (.mark lo hh k) := hv.1.1.trans_lt hv.1.2.2.1
      have := G.tight.spread 0 _ (.inl rfl) (.inr (.inr ⟨r', List.mem_of_getElem? hi', _, hb.facts.2.2.2, rfl⟩)) le_rfl hp
      have e : _ = ⌊F05.peelingTime P₀ * mosaicTime m₀ (.mark lo hh k)⌋₊ := e
      omega
  · exact absurd (h3 s hs hb) (G.tight.birth i r hi s hs).1
  · exact (P1648.not_covered G.adm G.sit hi nc nf hu hC).elim
  · have h0 : firstAt x₀ P₀ m₀ q i' = 0 := by
      by_contra hlt
      have h4 : l < firstAt x₀ P₀ m₀ q i' := h2 (.first i') ⟨r', hi', ha', .inr (.inl hj')⟩ (Nat.pos_of_ne_zero hlt)
      omega
    exact absurd h0 (G.tight.zero i' r' hi' hj')

/-- Before at the good stage, before everywhere. -/
theorem Good.lt_all (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {j s} (hj : q[j]? = some s) (hs : moves s = true) :
    ∀ (N : ℕ) {i r}, q[i]? = some r → moves r = true → r.address = s.address → firstAt x₀ P₀ m₀ q j ≤ firstAt x₀ P₀ m₀ q i + N → firstAt x₀ P₀ m₀ q i < firstAt x₀ P₀ m₀ q j →
      firstAt x P m q i < firstAt x P m q j := by
  intro N
  induction N with
  | zero => intro i r _ _ _ h1 h2; omega
  | succ N ih =>
    intro i r hi hr ha h1 h2
    have A₀ := G.adm.toFine
    have hne : i ≠ j := by rintro rfl; omega
    have ht : ∀ t, r ≠ .terminal r.address t := by
      intro t h
      rw [h] at hi
      obtain ⟨k1, k2⟩ := term_last A₀ hj hi hs ha.symm (Ne.symm hne)
      have := grow A₀ hj hs k2; omega
    obtain ⟨i', r', hi', hr', ha', key⟩ := G.next_piece hi hr ht
    have g0 := grow A₀ hi hr ht
    have g := grow A.toFine hi hr ht
    have k0 := key _ _ _ G.adm G.marks
    have k := key _ _ _ A hm
    have hle : lastAt x₀ P₀ m₀ q i ≤ firstAt x₀ P₀ m₀ q j := by
      rcases tri A₀ hi hj hr hs ha hne with h | h | ⟨-, -, h⟩
      · exact h
      · have : firstAt x₀ P₀ m₀ q j ≤ lastAt x₀ P₀ m₀ q j := by
          by_cases hts : ∃ t, s = .terminal s.address t
          · obtain ⟨t, h⟩ := hts
            rw [h] at hj
            rw [firstAt_eq hj, lastAt_eq hj]; exact le_rfl
          · exact (grow A₀ hj hs fun t h => hts ⟨t, h⟩).le
        omega
      · omega
    rcases hle.lt_or_eq with h | h
    · have := ih hi' hr' (ha'.trans ha) (by omega) (by omega)
      omega
    · have := G.eq_all hi' hj hr' hs (ha'.trans ha) (by omega) A hm
      omega

/-- **The order of the first steps is the same at every realization.** -/
theorem Good.order_all (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : moves r = true)
    (hs : moves s = true) (ha : r.address = s.address) : firstAt x P m q i < firstAt x P m q j ↔ firstAt x₀ P₀ m₀ q i < firstAt x₀ P₀ m₀ q j := by
  refine ⟨fun h => ?_, fun h => G.lt_all A hm hj hs (firstAt x₀ P₀ m₀ q j) hi hr ha (by omega) h⟩
  by_contra hn
  rcases (not_lt.1 hn).lt_or_eq with h' | h'
  · have := G.lt_all A hm hi hr (firstAt x₀ P₀ m₀ q i) hj hs ha.symm (by omega) h'; omega
  · have := G.eq_all hj hi hs hr ha.symm h' A hm; omega

/-- A piece begins at step 0 at every realization or at none. -/
theorem Good.zero_all (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {j s} (hj : q[j]? = some s) (hs : moves s = true) :
    0 < firstAt x P m q j ↔ 0 < firstAt x₀ P₀ m₀ q j := by
  obtain ⟨i, r, hi, hr, ha, h0⟩ := G.zero_piece hj hs
  have := G.order_all A hm hi hj hr hs ha
  rwa [h0, h0] at this

/-- **`Older` is read from the text.** -/
theorem Good.older_all (G : Good x₀ P₀ q m₀) (A : Adm x P q m) (hm : MarksSeparate q m) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) :
    Wiring.Older (readMosaicPiece x P q m i r) (readMosaicPiece x P q m j s) ↔ Wiring.Older (readMosaicPiece x₀ P₀ q m₀ i r) (readMosaicPiece x₀ P₀ q m₀ j s) := by
  unfold Wiring.Older
  rw [request_eq, request_eq, request_eq, request_eq]
  refine and_congr_right fun _ => forall_congr' fun ha => ?_
  by_cases hs : moves s = true
  swap
  · rw [K16.first_still (i := j) (by simpa using hs), K16.first_still (i := j) (by simpa using hs)]; simp
  by_cases hr : moves r = true
  · rw [← firstAt_eq hi, ← firstAt_eq hj, ← firstAt_eq hi, ← firstAt_eq hj]
    exact G.order_all A hm hi hj hr hs ha
  · rw [K16.first_still (i := i) (by simpa using hr), K16.first_still (i := i) (by simpa using hr), ← firstAt_eq hj, ← firstAt_eq hj]
    exact G.zero_all A hm hj hs

end CriticalFK.P2244
