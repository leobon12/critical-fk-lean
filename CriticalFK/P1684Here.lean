import CriticalFK.P1684Near
import CriticalFK.P1648New
import CriticalFK.P1647Settle

/-! P1684: the steps at which a piece of a caller begins or ends. No step before such a step is left out by the pieces. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1684
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs

/-- What is used of one late sample. -/
structure Nice (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Prop where
  adm : Adm x P (reqs c) m
  sit : Sit x P (reqs c) m
  clean : Clean x P (reqs c) m
  marks : c.key.marks = chartMarkKeys x c.key.requests
  pre : ∀ r ∈ reqs c, ∀ i ≤ r.address.length, ∀ j ≤ r.address.length, ∀ d d', mosaicCaller x (r.address.take i) = some d →
    mosaicCaller x (r.address.take j) = some d' → d.disk.key = d'.disk.key → r.address.take i = r.address.take j

/-- A piece of `n` begins or ends at the step `T`. -/
def Here (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) (n : S12.Address) (T : ℕ) : Prop :=
  ∃ i r, (reqs c)[i]? = some r ∧ r.address = n ∧ ¬ IsCentral r ∧ (∀ a, r ≠ .fresh a) ∧
    (T = firstAt x P m (reqs c) i ∨ T = lastAt x P m (reqs c) i)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {T : ℕ}

theorem kind_of {r : MosaicRequest} (h1 : ¬ IsCentral r) (h2 : ∀ a, r ≠ .fresh a) :
    r.isSweep = true ∨ r.isJump = true ∨ ∃ a t, r = .terminal a t := by
  cases r with
  | central t u => exact (h1 ⟨t, u, rfl⟩).elim
  | fresh a => exact (h2 a rfl).elim
  | terminal a t => exact .inr (.inr ⟨a, t, rfl⟩)
  | sweep => exact .inl rfl
  | _ => exact .inr (.inl rfl)

theorem moves_kind {i r} (h : Moves (reqs c) n i r) : ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a := by
  obtain ⟨-, -, h | h⟩ := h
  · exact ⟨(by rintro ⟨_, _, rfl⟩; cases h), (by rintro a rfl; cases h)⟩
  · exact ⟨(by rintro ⟨_, _, rfl⟩; cases h), (by rintro a rfl; cases h)⟩

theorem moves_here {i r} (h : Moves (reqs c) n i r) : Here c x P m n (firstAt x P m (reqs c) i) ∧ Here c x P m n (lastAt x P m (reqs c) i) :=
  ⟨⟨i, r, h.1, h.2.1, (moves_kind h).1, (moves_kind h).2, .inl rfl⟩, ⟨i, r, h.1, h.2.1, (moves_kind h).1, (moves_kind h).2, .inr rfl⟩⟩

theorem terminal_ends {i a t} (hi : (reqs c)[i]? = some (.terminal a t)) : lastAt x P m (reqs c) i = firstAt x P m (reqs c) i := by
  rw [firstAt_eq hi, lastAt_eq hi]; rfl

/-- Two pieces of one caller: one after the other, or two jumps at the same step. -/
theorem apart_of (N : Nice c x P m) {i r j s} (hi : Moves (reqs c) n i r) (hj : (reqs c)[j]? = some s) (ha : s.address = n)
    (h2 : ∀ a, s ≠ .fresh a) (h1 : ¬ IsCentral s) (hij : i ≠ j) :
    lastAt x P m (reqs c) i ≤ firstAt x P m (reqs c) j ∨
      (lastAt x P m (reqs c) j ≤ firstAt x P m (reqs c) i ∧ (s.isSweep = true ∨ s.isJump = true)) ∨
      (firstAt x P m (reqs c) i = firstAt x P m (reqs c) j ∧ r.isJump = true ∧ s.isJump = true) := by
  obtain ⟨hi, ha', hk⟩ := hi
  have hs := N.adm.separate i r j s hi hj hij
  rw [firstAt_eq hi, firstAt_eq hj, lastAt_eq hi, lastAt_eq hj]
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_false, or_true, or_self] at hk <;>
    cases s <;> first
      | exact (h1 ⟨_, _, rfl⟩).elim
      | exact (h2 _ rfl).elim
      | exact .inl (hs (ha'.trans ha.symm))
      | (have h := hs (ha'.trans ha.symm)
         simp only [MosaicRequest.isSweep, MosaicRequest.isJump, Bool.false_eq_true, or_false, or_true, and_true, true_and,
           false_and, and_false] at h ⊢
         first | exact h | exact h.imp_right fun h => h.imp_right And.left)

theorem jump_last (N : Nice c x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    lastAt x P m (reqs c) i = firstAt x P m (reqs c) i + 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, h⟩ := jump_data N.adm hi rfl hr
  exact h

/-- A piece which begins before `T` ends before `T`. -/
theorem here_end (N : Nice c x P m) (H : Here c x P m n T) {i r} (hi : Moves (reqs c) n i r) (hlt : firstAt x P m (reqs c) i < T) :
    lastAt x P m (reqs c) i ≤ T := by
  obtain ⟨j, s, hj, ha, h1, h2, hT⟩ := H
  have hii := moves_lt N.adm hi
  by_cases hij : i = j
  · subst hij
    rcases hT with rfl | rfl
    · omega
    · exact le_rfl
  have hle : firstAt x P m (reqs c) j ≤ lastAt x P m (reqs c) j := by
    rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
    · exact (moves_lt N.adm ⟨hj, ha, .inl h⟩).le
    · exact (moves_lt N.adm ⟨hj, ha, .inr h⟩).le
    · exact (terminal_ends hj).ge
  rcases apart_of N hi hj ha h2 h1 hij with h | ⟨h, h3⟩ | ⟨h, h3, h4⟩
  · rcases hT with rfl | rfl <;> omega
  · have := moves_lt N.adm ⟨hj, ha, h3⟩
    rcases hT with rfl | rfl <;> omega
  · have := jump_last N hi.1 h3
    have := jump_last N hj h4
    rcases hT with rfl | rfl <;> omega

theorem here_named (H : Here c x P m n T) : Named (reqs c) n := by
  obtain ⟨j, s, hj, rfl, h1, -, -⟩ := H
  exact named_of_occurs (occurs_of hj h1)

/-- No terminal of `n` is before `T`. -/
theorem here_terminal (N : Nice c x P m) (H : Here c x P m n T) {i u} (hi : (reqs c)[i]? = some (.terminal n u)) :
    T ≤ firstAt x P m (reqs c) i := by
  obtain ⟨j, s, hj, ha, h1, h2, hT⟩ := H
  by_cases hij : j = i
  · subst hij
    rcases hT with rfl | rfl
    · exact le_rfl
    · exact (terminal_ends hi).le
  rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
  · have hj' : Moves (reqs c) n j s := ⟨hj, ha, .inl h⟩
    have := moves_lt N.adm hj'
    rcases apart_of N hj' hi rfl (by rintro _ h; cases h) (by rintro ⟨_, _, h⟩; cases h) hij with h | ⟨-, h | h⟩ | ⟨-, -, h⟩
    · rcases hT with rfl | rfl <;> omega
    · cases h
    · cases h
    · cases h
  · have hj' : Moves (reqs c) n j s := ⟨hj, ha, .inr h⟩
    have := moves_lt N.adm hj'
    rcases apart_of N hj' hi rfl (by rintro _ h; cases h) (by rintro ⟨_, _, h⟩; cases h) hij with h | ⟨-, h | h⟩ | ⟨-, -, h⟩
    · rcases hT with rfl | rfl <;> omega
    · cases h
    · cases h
    · cases h
  · have hs := N.adm.separate j _ i _ hj hi hij
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    exact (hs ha).elim

/-- **No step before a piece is left out.** -/
theorem here_cover (N : Nice c x P m) (H : Here c x P m n T) :
    ∀ l < T, ∃ i r, Moves (reqs c) n i r ∧ firstAt x P m (reqs c) i ≤ l ∧ l < lastAt x P m (reqs c) i := by
  refine covered N.adm N.sit N.clean (here_named H) (fun i u hi => here_terminal N H hi) ?_
  rintro ⟨a, s, i, r, -, hu, h⟩
  obtain ⟨j, r', hj, rfl, h1, h2, -⟩ := H
  exact P1647.no_cover N.adm N.sit h hj h1 h2 hu

/-- **A disk with a working piece is cut off at a designated jump.** -/
theorem birth_here (N : Nice c x P m) {j : ℕ} {r0 : MosaicRequest} {s : ℕ} (hj : (reqs c)[j]? = some r0) (h1 : ¬ IsCentral r0) (h2 : ∀ a, r0 ≠ .fresh a)
    (hu : Under (child n s) r0.address) : ∃ k r, (reqs c)[k]? = some r ∧ r.address = n ∧ r.isJump = true ∧
      firstAt x P m (reqs c) k = birthStep x n s := by
  have ho : Occurs (reqs c) (child n s) := (occurs_of hj h1).up hu
  obtain ⟨i, r, hi, h3, h4⟩ := covered N.adm N.sit N.clean (T := birthStep x n s + 1) (named_parent ho) (fun i u hi => by
      by_contra h
      exact P1647.no_cover N.adm N.sit (i := i) (r := .terminal n u) ⟨hi, .inr ⟨⟨u, rfl⟩, by omega⟩⟩ hj h1 h2 hu) (by
      rintro ⟨b, s', i, r, -, hu', h⟩
      exact P1647.no_cover N.adm N.sit h hj h1 h2 (hu'.trans (.trans (.single ⟨s, rfl⟩) hu))) _ (Nat.lt_succ_self _)
  obtain ⟨hi0, ha, hk | hk⟩ := id hi
  · exfalso
    cases r <;> simp [MosaicRequest.isSweep] at hk
    subst ha
    exact P1647.no_cover N.adm N.sit ⟨hi0, .inl ⟨⟨_, _, rfl⟩, h3, h4⟩⟩ hj h1 h2 hu
  · have := jump_last N hi0 hk
    exact ⟨i, r, hi0, ha, hk, by omega⟩

theorem jump_after {i r} (N : Nice c x P m) (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    (readMosaicPiece x P (reqs c) m i r).after = mosaicState x r.address (lastAt x P m (reqs c) i) := by
  have hv := N.adm.valid i r hi
  obtain ⟨d, hd⟩ := caller_of hv (by rintro ⟨_, _, rfl⟩; cases hr)
  obtain ⟨z, e, h1, h2, h3, h4⟩ := jump_before hi hr hv
  obtain ⟨-, -, -, -, -, h6⟩ := step_data hd h2
  rw [jump_last N hi hr, firstAt_eq hi, h6]
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
  all_goals
    simp only [readMosaicPiece, MosaicRequest.address] at h4 ⊢
    split at h4
    · simp at h4
    · simp only [List.cons.injEq, and_true] at h4
      rw [← h4]

/-- The state at a measured step: active and target slot weigh nothing. -/
theorem here_state (N : Nice c x P m) (H : Here c x P m n T) : ∃ z, mosaicState x n T = some z ∧ z.Valid ∧
    ∀ w ∈ P1630.even c x P m, w z.frame.active = 0 ∧ w z.frame.target = 0 := by
  have hn := here_named H
  obtain ⟨d, hd⟩ := N.sit.caller hn
  have h0 : 0 < (mosaicTrace x n).length := by
    obtain ⟨l, e, t, -, he, -⟩ := N.sit.flag n hn .zero trivial
    exact List.length_pos_of_mem (List.mem_of_getElem? he)
  obtain ⟨i, r, hi, rfl, h1, h2, hT⟩ := H
  have hv := N.adm.valid i r hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
  obtain ⟨z', hz'⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  have s1 : mosaicState x r.address (firstAt x P m (reqs c) i) = some z := by
    rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
    · cases r <;> simp [MosaicRequest.isSweep] at h
      rw [firstAt_eq hi]; exact hz
    · obtain ⟨z1, e, k1, -, k3, -⟩ := jump_before hi h hv
      rw [firstAt_eq hi, k1, ← k3, hz]
    · rw [firstAt_eq hi]; exact hz
  have s2 : mosaicState x r.address (lastAt x P m (reqs c) i) = some z' := by
    rcases kind_of h1 h2 with h | h | ⟨a, t, rfl⟩
    · cases r <;> simp [MosaicRequest.isSweep] at h
      rw [lastAt_eq hi]; exact hz'
    · rw [← jump_after N hi h, hz']
    · rw [lastAt_eq hi]; exact hz'
  rcases hT with rfl | rfl
  · exact ⟨z, s1, P1647.valid_state hd h0 s1, fun w hw => even_piece hw hi (.inl hz)⟩
  · exact ⟨z', s2, P1647.valid_state hd h0 s2, fun w hw => even_piece hw hi (.inr hz')⟩

theorem here_zero (N : Nice c x P m) (H : Here c x P m n T) : Here c x P m n 0 := by
  rcases Nat.eq_zero_or_pos T with rfl | h
  · exact H
  · obtain ⟨i, r, hi, h1, -⟩ := here_cover N H 0 h
    have := (moves_here (x := x) (P := P) (m := m) hi).1
    rwa [Nat.le_zero.1 h1] at this

end CriticalFK.P1684
