import CriticalFK.P1683Cover
import CriticalFK.P1514
import CriticalFK.P881Plan
import CriticalFK.P1336Side

/-! P1336: one late stage. The pieces of one caller, their order, and the lengths before and after each of them. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1336
open S08 I01 S03 P872 P873 P865 P1514 P1683

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

/-- Nothing swallows a disk above a piece. -/
theorem anc (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) {j : ℕ} {r : MosaicRequest} (hj : (P1683.reqs c)[j]? = some r)
    (hs : ¬ IsCentral r) (hf : ∀ a, r ≠ .fresh a) :
    ¬ ∃ a s i r', Occurs (P1683.reqs c) (child a s) ∧ Under (child a s) r.address ∧
      Covers x P m (P1683.reqs c) i r' a (birthStep x a s) := by
  rintro ⟨a, s, i, r', -, hu, h⟩
  have hn := named_of_occurs (occurs_of hj hs)
  obtain ⟨d, hd⟩ := S.caller hn
  obtain ⟨e, c', hc', he, k1, k2⟩ := below_birth hu hd
  have hne : i ≠ j := by
    rintro rfl
    obtain rfl := Option.some.inj (h.1.symm.trans hj)
    have := hu.length.1
    rw [child_length, h.address] at this
    omega
  obtain ⟨a1, a2⟩ := A.apart i r' j r h.1 hj hne
  have hsw := swallow hc' (S.valid i r' h.1) h
  rcases witness S hj hs hf with ⟨d', h1, h2⟩ | ⟨t, h1, h2⟩
  · exact Set.disjoint_left.mp a1 (hsw.1 e he (k1 h2)) h1
  · exact a2 t ⟨hsw.2 t (k2 (k1 h2)), h1⟩

theorem moves_plain {q : MosaicRequests} {n i r} (h : Moves q n i r) : ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a := by
  obtain ⟨-, -, h⟩ := h
  constructor
  · rintro ⟨t, u, rfl⟩; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h
  · rintro a rfl; simp [MosaicRequest.isSweep, MosaicRequest.isJump] at h

/-- Two pieces of one caller which begin at the same step are slices of one ring. -/
theorem both_rings (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) {n i r j s} (h : Moves (P1683.reqs c) n i r)
    (h' : Moves (P1683.reqs c) n j s) (hij : i ≠ j)
    (hf : firstAt x P m (P1683.reqs c) i = firstAt x P m (P1683.reqs c) j) : isRing r = true ∧ isRing s = true := by
  have l1 := moves_lt A h
  have l2 := moves_lt A h'
  obtain ⟨hi, ha, hk⟩ := id h
  obtain ⟨hj, ha', hk'⟩ := id h'
  have hs := A.separate i r j s hi hj hij
  have hjump : r.isJump = true ∧ s.isJump = true := by
    rw [firstAt_eq hi, lastAt_eq hi] at l1
    rw [firstAt_eq hj, lastAt_eq hj] at l2
    rw [firstAt_eq hi, firstAt_eq hj] at hf
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r <;> cases s <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address] <;> omega
  obtain ⟨-, -, e, -, -, he, -⟩ := jump_data A hi ha hjump.1
  have he' := he
  rw [hf] at he'
  rcases jump_kind A hi hjump.1 ha he with ⟨⟨_, _, h1⟩, h2, -⟩ | ⟨⟨_, _, h1⟩, -, h2⟩ <;>
    rcases jump_kind A hj hjump.2 ha' he' with ⟨⟨_, _, h3⟩, h4, -⟩ | ⟨⟨_, _, h3⟩, -, h4⟩
  · exfalso
    obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by cases r <;> simp_all [isBridge]
    obtain ⟨a', ε', rfl⟩ : ∃ a ε, s = .bridge a ε := by cases s <;> simp_all [isBridge]
    obtain rfl : a = n := ha
    obtain rfl : a' = a := ha'
    exact bridges_apart S hi hj (by rw [← firstAt_eq hi, ← firstAt_eq hj]; exact hf) (A.apart i _ j _ hi hj hij).1
  · rw [h1] at h3; cases h3
  · rw [h1] at h3; cases h3
  · exact ⟨h2, h4⟩

theorem last_same (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) {n i r j s} (h : Moves (P1683.reqs c) n i r)
    (h' : Moves (P1683.reqs c) n j s) (hf : firstAt x P m (P1683.reqs c) i = firstAt x P m (P1683.reqs c) j) :
    lastAt x P m (P1683.reqs c) i = lastAt x P m (P1683.reqs c) j := by
  by_cases hij : i = j
  · rw [hij]
  obtain ⟨h1, h2⟩ := both_rings A S h h' hij hf
  obtain ⟨-, -, -, -, -, -, -, -, k1⟩ := jump_data A h.1 h.2.1 (ring_jump h1).1
  obtain ⟨-, -, -, -, -, -, -, -, k2⟩ := jump_data A h'.1 h'.2.1 (ring_jump h2).1
  omega

/-- A terminal comes after all pieces. -/
theorem before_terminal (A : Adm x P (P1683.reqs c) m) {n i r k u} (h : Moves (P1683.reqs c) n i r)
    (hk : (P1683.reqs c)[k]? = some (.terminal n u)) : lastAt x P m (P1683.reqs c) i ≤ firstAt x P m (P1683.reqs c) k := by
  obtain ⟨hi, ha, hm⟩ := h
  have hne : i ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (hi.symm.trans hk)
    simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hm
  have hs := A.separate i r k _ hi hk hne
  rw [firstAt_eq hk, lastAt_eq hi]
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]

/-- **A piece which does not begin at the start begins where another one ends.** -/
theorem pred (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) (C : Clean x P (P1683.reqs c) m) {n : S12.Address} {i : ℕ} {r : MosaicRequest}
    (h : Moves (P1683.reqs c) n i r ∨ ∃ u, (P1683.reqs c)[i]? = some r ∧ r = .terminal n u) (h0 : 0 < firstAt x P m (P1683.reqs c) i) :
    ∃ i' r', Moves (P1683.reqs c) n i' r' ∧ lastAt x P m (P1683.reqs c) i' = firstAt x P m (P1683.reqs c) i := by
  obtain ⟨hi, ha, hc, hf⟩ : (P1683.reqs c)[i]? = some r ∧ r.address = n ∧ ¬ IsCentral r ∧ ∀ a, r ≠ .fresh a := by
    rcases h with h | ⟨u, hi, rfl⟩
    · exact ⟨h.1, h.2.1, moves_plain h⟩
    · exact ⟨hi, rfl, (by rintro ⟨_, _, h⟩; cases h), by simp⟩
  obtain ⟨i', r', h', h1, h2⟩ := covered A S C (T := firstAt x P m (P1683.reqs c) i) (ha ▸ named_of_occurs (occurs_of hi hc))
    (fun k u hk => by
      rcases h with h | ⟨u', -, rfl⟩
      · exact (moves_lt A h).le.trans (before_terminal A h hk)
      · rw [terminal_unique A hi hk]) (ha ▸ anc A S hi hc hf) (firstAt x P m (P1683.reqs c) i - 1) (by omega)
  refine ⟨i', r', h', ?_⟩
  rcases h with h | ⟨u, -, rfl⟩
  · have hne : i' ≠ i := by rintro rfl; omega
    have := moves_lt A h
    rcases moves_apart A h' h hne with h3 | h3 | h3 <;> omega
  · have := before_terminal A h' hi
    omega

/-- Left and right length at step `l` of the caller `n`. -/
def ln (x : PalmSample) (n : S12.Address) (l : ℕ) : ℤ × ℤ := P881.lens (x := x) (mosaicState x n l)

theorem ln_eq {n l z} (h : mosaicState x n l = some z) : ln x n l = ((z.frame.lengths.left : ℤ), (z.frame.lengths.right : ℤ)) := by
  rw [ln, h]; rfl

theorem piece_get {i r} (hi : (P1683.reqs c)[i]? = some r) : (finiteMosaicPieces x P c.key.requests m)[i]? =
    some (readMosaicPiece x P (P1683.reqs c) m i r) := by
  rw [pieces_get, pieceAt, hi]; rfl

theorem jump_after {i r z e} (hr : r.isJump = true) (hz : (readMosaicPiece x P (P1683.reqs c) m i r).before = some z)
    (he : (readMosaicPiece x P (P1683.reqs c) m i r).events = [e]) :
    (readMosaicPiece x P (P1683.reqs c) m i r).after = some e.after := by
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hr
  all_goals
    simp only [readMosaicPiece] at hz he ⊢
    split at he
    · cases he
    · simp only [List.cons.injEq, and_true] at he ⊢; rw [← he]

theorem ends_eq (A : Adm x P (P1683.reqs c) m) {n i r} (h : Moves (P1683.reqs c) n i r) :
    P881.before c i x P m = ln x n (firstAt x P m (P1683.reqs c) i) ∧
    P881.after c i x P m = ln x n (lastAt x P m (P1683.reqs c) i) := by
  obtain ⟨hi, ha, hk⟩ := h
  unfold P881.before P881.after
  rw [piece_get hi, firstAt_eq hi, lastAt_eq hi]
  simp only [Option.bind_some]
  rcases hk with hk | hk
  · cases r <;> simp [MosaicRequest.isSweep] at hk
    subst ha; exact ⟨rfl, rfl⟩
  · obtain ⟨d, z, e, hd, hz, he, hb, hev, hl⟩ := jump_data A hi ha hk
    obtain ⟨-, -, -, -, -, h1⟩ := step_data hd he
    rw [← firstAt_eq hi, ← lastAt_eq hi, hl, hb, jump_after hk hb hev, ln, ln, hz, h1]
    exact ⟨rfl, rfl⟩

theorem terminal_eq {n i u} (hi : (P1683.reqs c)[i]? = some (.terminal n u)) :
    P881.before c i x P m = ln x n (firstAt x P m (P1683.reqs c) i) ∧
    P881.after c i x P m = ln x n (firstAt x P m (P1683.reqs c) i) := by
  unfold P881.before P881.after
  rw [piece_get hi, firstAt_eq hi]
  exact ⟨rfl, rfl⟩

/-- The size read at a terminal is the perimeter. -/
theorem size_eq (A : Adm x P (P1683.reqs c) m) (S : Sit x P (P1683.reqs c) m) {n i u} (hi : (P1683.reqs c)[i]? = some (.terminal n u))
    (h0 : 0 < firstAt x P m (P1683.reqs c) i) : P881.terminalSize c i x P m =
      (ln x n (firstAt x P m (P1683.reqs c) i)).1 + (ln x n (firstAt x P m (P1683.reqs c) i)).2 + 2 := by
  obtain ⟨z, hz, -⟩ := A.alive i n u hi
  have hz' : mosaicState x n (firstAt x P m (P1683.reqs c) i) = some z := by rw [firstAt_eq hi]; exact hz
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs (occurs_terminal hi .refl))
  have hv := P656.valid_perimeter (state_valid hd hz' (.inl h0))
  have : P881.terminalSize c i x P m = z.disk.filling.1 := by
    unfold P881.terminalSize
    simp only [slotRowValue, piece_get hi, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz, Option.map_some]
    split_ifs
    · rfl
    · exact congrArg Nat.cast (reroot_size _ _)
  rw [this, ln_eq hz', hv]
  simp [SideLengths.perimeter]

end CriticalFK.P1336
