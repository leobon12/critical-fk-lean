import CriticalFK.P1514Who

/-! P1514: the clause `Separate` passes to a stage with the same order. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem bridge_outer (i : ℕ) (a : S12.Address) (ε : ℚ) : (readMosaicPiece x P q m i (.bridge a ε)).outerStart = 0 ∧
    (readMosaicPiece x P q m i (.bridge a ε)).outerStop = 0 := by
  cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
  | none => simp [readMosaicPiece, MosaicRequest.address, hj]
  | some je =>
    obtain ⟨j', h1, h⟩ := Option.bind_eq_some_iff.mp hj
    obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    have h3 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
    rw [h2] at h3
    simp only [readMosaicPiece, MosaicRequest.address, hj]
    cases hs : e'.step <;> simp_all

/-- The lower cut of a valid slice is not negative. -/
theorem cuts_nonneg {i r} (hr : isRing r = true ∨ IsCentral r) (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    0 ≤ (cuts m r).1 ∧ (cuts m r).1 < (cuts m r).2 := by
  cases r with
  | face a ε => exact ⟨le_rfl, one_pos⟩
  | chunk a ε t u =>
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    obtain ⟨-, -, -, -, -, -, -, -, h0, h1, hlt, h2, e, he, side, runs, hs, -⟩ := hv
    refine ⟨h0, ?_⟩
    have hr' : isRing (.chunk a ε t u) = true := rfl
    by_contra hn
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj] at hlt
    | some je =>
      simp only [readMosaicPiece, MosaicRequest.address, hj] at hlt
      exact absurd hlt (not_lt.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  | central t u =>
    unfold MosaicPiece.Valid at hv
    rw [request_eq] at hv
    obtain ⟨-, -, -, -, -, -, -, h0, h1, hlt, -⟩ := hv
    refine ⟨h0, ?_⟩
    by_contra hn
    exact absurd hlt (not_lt.2 (Nat.floor_mono (mul_le_mul_of_nonneg_left (not_lt.1 hn) (Nat.cast_nonneg _))))
  | _ => rcases hr with hr | ⟨_, _, hr⟩ <;> simp [isRing] at hr

/-- The outer order of two slices of one axis. -/
theorem outer_iff {N : ℕ} (h : Spread m q N) {i i' : ℕ} {r r'} (hi : q[i]? = some r) (hi' : q[i']? = some r')
    (h0 : 0 ≤ (cuts m r').1) :
    ⌊(N : ℝ) * (cuts m r).2⌋₊ ≤ ⌊(N : ℝ) * (cuts m r').1⌋₊ ↔ (cuts m r).2 ≤ (cuts m r').1 :=
  h.le_iff (cuts_cut hi).2 (cuts_cut hi').1 h0

theorem ring_outer' (S : Sit x P q m) {i r} (hi : q[i]? = some r) (hr : isRing r = true) :
    ∃ N, Spread m q N ∧ (∃ e side runs, (mosaicTrace x r.address)[(readMosaicPiece x P q m i r).first]? = some e ∧
      e.step = .face side runs ∧ runs.length = N) ∧
      (readMosaicPiece x P q m i r).outerStart = ⌊(N : ℝ) * (cuts m r).1⌋₊ ∧
      (readMosaicPiece x P q m i r).outerStop = ⌊(N : ℝ) * (cuts m r).2⌋₊ := by
  obtain ⟨c, e, z, side, runs, -, he, -, -, -, hs, -⟩ := ring_read hr (S.valid i r hi)
  exact ⟨_, S.ring i r hi hr e side runs (by rw [firstAt_eq hi]; exact he) hs, ⟨e, side, runs, he, hs, rfl⟩,
    ring_outer hr (S.valid i r hi) he hs⟩

/-- Two ring slices at one step: the order of the slices is the order of the cuts. -/
theorem ring_iff (S : Sit x P q m) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (hr : isRing r = true)
    (hs : isRing s = true) (ha : r.address = s.address)
    (hf : (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m j s).first) :
    ((readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j s).outerStart ↔ (cuts m r).2 ≤ (cuts m s).1) := by
  obtain ⟨N, h1, ⟨e, sd, runs, he, hs1, hN⟩, -, h2⟩ := ring_outer' S hi hr
  obtain ⟨N', h1', ⟨e', sd', runs', he', hs1', hN'⟩, h3, -⟩ := ring_outer' S hj hs
  rw [ha, hf] at he
  obtain rfl := Option.some.inj (he.symm.trans he')
  rw [hs1] at hs1'
  cases hs1'
  obtain rfl : N = N' := hN.symm.trans hN'
  rw [h2, h3]
  exact outer_iff h1 hi hj (cuts_nonneg (.inl hs) (S.valid j s hj)).1

theorem works_of {i r} (hi : q[i]? = some r) (h : r.isSweep = true ∨ r.isJump = true ∨ ∃ t, r = .terminal r.address t) :
    Works q r.address i r := ⟨hi, rfl, h⟩

theorem works_named {n i r} (h : Works q n i r) : Named q n := by
  obtain ⟨hi, rfl, h⟩ := h
  refine named_of_occurs (occurs_of hi ?_)
  rintro ⟨t, u, rfl⟩
  rcases h with h | h | ⟨_, h⟩ <;> simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h

theorem last_first (E : Same x P y P' q m) {n i j r s} (h : Works q n i r) (h' : Works q n j s) :
    ((readMosaicPiece x P q m i r).last ≤ (readMosaicPiece x P q m j s).first ↔
      (readMosaicPiece y P' q m i r).last ≤ (readMosaicPiece y P' q m j s).first) := by
  have := E n (works_named h) (.last i) (.first j) ⟨r, h⟩ ⟨s, h'⟩
  simp only [val, firstAt_eq h'.1, lastAt_eq h.1] at this
  exact this

theorem first_first (E : Same x P y P' q m) {n i j r s} (h : Works q n i r) (h' : Works q n j s) :
    ((readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m j s).first ↔
      (readMosaicPiece y P' q m i r).first = (readMosaicPiece y P' q m j s).first) := by
  have := E.eq (works_named h) (u := .first i) (w := .first j) ⟨r, h⟩ ⟨s, h'⟩
  simp only [val, firstAt_eq h'.1, firstAt_eq h.1] at this
  exact this

/-- Two jumps at one step. -/
theorem jump_outer (Sx : Sit x P q m) (Sy : Sit y P' q m) {i j r s} (hi : q[i]? = some r) (hj : q[j]? = some s)
    (hr : r.isJump = true) (hs : s.isJump = true) (ha : r.address = s.address)
    (hf : (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m j s).first)
    (hf' : (readMosaicPiece y P' q m i r).first = (readMosaicPiece y P' q m j s).first)
    (h : (readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j s).outerStart) :
    (readMosaicPiece y P' q m i r).outerStop ≤ (readMosaicPiece y P' q m j s).outerStart ∨
      (readMosaicPiece y P' q m j s).outerStop ≤ (readMosaicPiece y P' q m i r).outerStart := by
  by_cases h1 : isRing r = true
  · by_cases h2 : isRing s = true
    · exact .inl ((ring_iff Sy hi hj h1 h2 ha hf').2 ((ring_iff Sx hi hj h1 h2 ha hf).1 h))
    · cases s with
      | bridge a ε => right; rw [(bridge_outer j a ε).2]; exact Nat.zero_le _
      | _ => first | exact (h2 rfl).elim | simp [MosaicRequest.isJump] at hs
  · cases r with
    | bridge a ε => left; rw [(bridge_outer i a ε).2]; exact Nat.zero_le _
    | _ => first | exact (h1 rfl).elim | simp [MosaicRequest.isJump] at hr

theorem central_iff (S : Sit x P q m) {i j t u t' u'} (hi : q[i]? = some (.central t u)) (hj : q[j]? = some (.central t' u')) :
    (readMosaicPiece x P q m i (.central t u)).outerStop ≤ (readMosaicPiece x P q m j (.central t' u')).outerStart ↔
      (cuts m (.central t u)).2 ≤ (cuts m (.central t' u')).1 :=
  outer_iff S.blue hi hj (cuts_nonneg (.inr ⟨_, _, rfl⟩) (S.valid j _ hj)).1

/-- **`Separate` passes to the second stage.** -/
theorem separate_of (Sx : Sit x P q m) (Sy : Sit y P' q m) (E : Same x P y P' q m) {i j r s}
    (hi : q[i]? = some r) (hj : q[j]? = some s)
    (h : (readMosaicPiece x P q m i r).Separate (readMosaicPiece x P q m j s)) :
    (readMosaicPiece y P' q m i r).Separate (readMosaicPiece y P' q m j s) := by
  have key : ∀ n, Works q n i r → Works q n j s →
      ((readMosaicPiece x P q m i r).last ≤ (readMosaicPiece x P q m j s).first ∨
        (readMosaicPiece x P q m j s).last ≤ (readMosaicPiece x P q m i r).first ∨
        (r.isJump = true ∧ s.isJump = true ∧ (readMosaicPiece x P q m i r).first = (readMosaicPiece x P q m j s).first ∧
          ((readMosaicPiece x P q m i r).outerStop ≤ (readMosaicPiece x P q m j s).outerStart ∨
            (readMosaicPiece x P q m j s).outerStop ≤ (readMosaicPiece x P q m i r).outerStart))) →
      ((readMosaicPiece y P' q m i r).last ≤ (readMosaicPiece y P' q m j s).first ∨
        (readMosaicPiece y P' q m j s).last ≤ (readMosaicPiece y P' q m i r).first ∨
        (r.isJump = true ∧ s.isJump = true ∧ (readMosaicPiece y P' q m i r).first = (readMosaicPiece y P' q m j s).first ∧
          ((readMosaicPiece y P' q m i r).outerStop ≤ (readMosaicPiece y P' q m j s).outerStart ∨
            (readMosaicPiece y P' q m j s).outerStop ≤ (readMosaicPiece y P' q m i r).outerStart))) := by
    intro n w w' h
    rcases h with h | h | ⟨h1, h2, h3, h4⟩
    · exact .inl ((last_first E w w').1 h)
    · exact .inr (.inl ((last_first E w' w).1 h))
    · have h5 := (first_first E w w').1 h3
      have ha : r.address = s.address := w.2.1.trans w'.2.1.symm
      refine .inr (.inr ⟨h1, h2, h5, ?_⟩)
      rcases h4 with h4 | h4
      · exact jump_outer Sx Sy hi hj h1 h2 ha h3 h5 h4
      · exact (jump_outer Sx Sy hj hi h2 h1 ha.symm h3.symm h5.symm h4).symm
  have l1 : ∀ n, Works q n i r → Works q n j s →
      ((readMosaicPiece x P q m i r).last ≤ (readMosaicPiece x P q m j s).first) →
      (readMosaicPiece y P' q m i r).last ≤ (readMosaicPiece y P' q m j s).first := fun n w w' => (last_first E w w').1
  have l2 : ∀ n, Works q n i r → Works q n j s →
      ((readMosaicPiece x P q m j s).last ≤ (readMosaicPiece x P q m i r).first) →
      (readMosaicPiece y P' q m j s).last ≤ (readMosaicPiece y P' q m i r).first := fun n w w' => (last_first E w' w).1
  unfold MosaicPiece.Separate at h ⊢
  rw [request_eq, request_eq] at h ⊢
  by_cases hrc : IsCentral r ∧ IsCentral s
  · obtain ⟨⟨t, u, rfl⟩, t', u', rfl⟩ := hrc
    exact h.imp (fun h => (central_iff Sy hi hj).2 ((central_iff Sx hi hj).1 h))
      (fun h => (central_iff Sy hj hi).2 ((central_iff Sx hj hi).1 h))
  have w : ∀ n, r.address = n → (r.isSweep = true ∨ r.isJump = true ∨ ∃ t, r = .terminal n t) → Works q n i r :=
    fun n h1 h2 => ⟨hi, h1, h2⟩
  have w' : ∀ n, s.address = n → (s.isSweep = true ∨ s.isJump = true ∨ ∃ t, s = .terminal n t) → Works q n j s :=
    fun n h1 h2 => ⟨hj, h1, h2⟩
  cases r <;> cases s <;> first
    | trivial
    | exact h
    | exact (hrc ⟨⟨_, _, rfl⟩, _, _, rfl⟩).elim
    | exact fun ha => key _ (w _ ha (by simp [MosaicRequest.isSweep, MosaicRequest.isJump])) (w' _ rfl (by simp [MosaicRequest.isSweep, MosaicRequest.isJump])) (h ha)
    | exact fun ha => l1 _ (w _ ha (by simp [MosaicRequest.isSweep, MosaicRequest.isJump])) (w' _ rfl (by simp)) (h ha)
    | exact fun ha => l2 _ (w _ rfl (by simp [MosaicRequest.address])) (w' _ ha (by simp [MosaicRequest.isSweep, MosaicRequest.isJump])) (h ha)

end CriticalFK.P1514
