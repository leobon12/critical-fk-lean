import CriticalFK.P1683Walk
import CriticalFK.P1514Cover
import CriticalFK.P865Rows

/-! P1683: no step of a caller before its terminal, or before a birth above a terminal, is left out by the pieces. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1683
open I01 S03 P872 P873 P875 P865 P1514

/-- What holds at late stages of almost every sample: births of named children are at positive steps, no two are at
neighbouring steps, and a sweep ends at a birth only if a jump is designated there. -/
structure Clean (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  pos : ∀ n s, Occurs q (child n s) → birthStep x n s ≠ 0
  next : ∀ n s s', Occurs q (child n s) → Occurs q (child n s') → birthStep x n s' + 1 ≠ birthStep x n s
  last : ∀ n s i t u, Occurs q (child n s) → q[i]? = some (.sweep n t u) → lastAt x P m q i = birthStep x n s →
    ∃ k r, q[k]? = some r ∧ r.isJump = true ∧ r.address = n ∧ firstAt x P m q k = birthStep x n s

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

/-- Nothing swallows the birth of a disk above a terminal. -/
theorem free (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) {i0 : ℕ} {a : S12.Address} {t0 : MosaicTime} (h0 : (reqs c)[i0]? = some (MosaicRequest.terminal a t0)) {b s}
    (hu : Under (child b s) a) : ¬ ∃ i r, Covers x P m (reqs c) i r b (birthStep x b s) := by
  rintro ⟨i, r, h⟩
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs (occurs_terminal h0 .refl))
  obtain ⟨z, hz, hp⟩ := A.alive i0 a t0 h0
  have hz' : mosaicState x a (readMosaicPiece x P (reqs c) m i0 (.terminal a t0)).first = some z := hz
  have hmem : z.disk.dart (P656.slotDart z.disk hp 0) ∈ range z.disk.dart := ⟨_, rfl⟩
  obtain ⟨e, c', hc', he, k1, -⟩ := below_birth hu hd
  have h1 := (swallow hc' (A.valid i r h.1) h).1 e he (k1 (st_sub hd _ ⟨z, hz', hmem⟩))
  have hne : i ≠ i0 := by
    rintro rfl
    obtain rfl := Option.some.inj (h.1.symm.trans h0)
    have h2 : a = b := h.address
    have := hu.length.1
    rw [child_length, h2] at this
    omega
  exact Set.disjoint_left.mp (A.apart i r i0 _ h.1 h0 hne).1 h1 ((terminal_cell hz').2 ▸ hmem)

/-- **Every step is taken by a sweep or by a designated jump.** -/
theorem covered (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) {n T} (hn : Named (reqs c) n)
    (hT : ∀ i u, (reqs c)[i]? = some (MosaicRequest.terminal n u) → T ≤ firstAt x P m (reqs c) i)
    (anc : ¬ ∃ a s i r, Occurs (reqs c) (child a s) ∧ Under (child a s) n ∧ Covers x P m (reqs c) i r a (birthStep x a s)) :
    ∀ l < T, ∃ i r, Moves (reqs c) n i r ∧ firstAt x P m (reqs c) i ≤ l ∧ l < lastAt x P m (reqs c) i := by
  have B := births_of S A.unique
  obtain ⟨d, hd⟩ := S.caller hn
  have sweep : ∀ {l i r}, l < T → Covers x P m (reqs c) i r n l →
      ∃ t u, r = .sweep n t u ∧ firstAt x P m (reqs c) i ≤ l ∧ l < lastAt x P m (reqs c) i := by
    rintro l i r hl ⟨h0, ⟨⟨t, u, rfl⟩, h1, h2⟩ | ⟨⟨u, rfl⟩, h1⟩⟩
    · exact ⟨t, u, rfl, h1, h2⟩
    · have := hT i u h0; omega
  -- a step which is not the birth of a named child is swallowed
  have main : ∀ l < T, (∃ i r, Covers x P m (reqs c) i r n l) ∨ ∃ s, Occurs (reqs c) (child n s) ∧ birthStep x n s = l := by
    intro l hl
    obtain ⟨u, hu, hu1, hu2⟩ := last_label (y := x) (P' := P) (m := m) (q := reqs c) n l
    obtain ⟨l', e, t, a1, a2, a3, a4, a5⟩ := S.flag n hn u hu
    rcases who A S B hn (child_at hd a2 a3) with ⟨i, r, h⟩ | ⟨s, ho, hb, -⟩ | h | ⟨i, r, -, -, -, -, -, h⟩
    · exact .inl ⟨i, r, (Covers.next hu1 hu2).2 ((Covers.next a1 a4).1 h)⟩
    · refine .inr ⟨s, ho, ?_⟩
      have h1 := a5 s ho hb
      have h2 := hu2 (.after s) ho (by rw [← h1]; exact Nat.lt_succ_self _)
      change _ < birthStep x n s + 1 at h2
      omega
    · exact (anc h).elim
    · exact (h e a2 a3).elim
  intro l hl
  rcases main l hl with ⟨i, r, h⟩ | ⟨s, ho, rfl⟩
  · obtain ⟨t, u, rfl, h1, h2⟩ := sweep hl h
    exact ⟨i, _, ⟨h.1, rfl, .inl rfl⟩, h1, h2⟩
  · have h0 := C.pos n s ho
    rcases main (birthStep x n s - 1) (by omega) with ⟨i, r, h⟩ | ⟨s', ho', h'⟩
    · obtain ⟨t, u, rfl, h1, h2⟩ := sweep (by omega) h
      by_cases h3 : lastAt x P m (reqs c) i = birthStep x n s
      · obtain ⟨k, r, k1, k2, k3, k4⟩ := C.last n s i t u ho h.1 h3
        obtain ⟨-, -, -, -, -, -, -, -, k5⟩ := jump_data A k1 k3 k2
        exact ⟨k, r, ⟨k1, k3, .inr k2⟩, k4.le, by omega⟩
      · exact ⟨i, _, ⟨h.1, rfl, .inl rfl⟩, by omega, by omega⟩
    · exact (C.next n s s' ho ho' (by omega)).elim

/-- **The disk of a caller above a terminal is good at its birth.** -/
theorem good_birth (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) {i0 : ℕ} {a : S12.Address} {t0 : MosaicTime}
    (h0 : (reqs c)[i0]? = some (MosaicRequest.terminal a t0)) :
    Good c x P m ((reqs c).length + 2) (siz x a 0) (rim x a 0) := by
  have ho : Occurs (reqs c) a := occurs_terminal h0 .refl
  obtain ⟨d, hd⟩ := S.caller (named_of_occurs ho)
  have hz := P874.requestState_zero hd
  have e1 : siz x a 0 = d.disk.filling.1 := siz_eq hz
  have e2 : ∀ w, rim x a 0 w = total d.disk.boundary w := rim_eq hz
  have hch : ∀ i ∈ centrals (reqs c), ∃ r, (reqs c)[i]? = some r ∧ r.isChunk = true := fun i hi => by
    obtain ⟨t, u, h⟩ := mem_centrals.1 hi; exact ⟨_, h, rfl⟩
  obtain ⟨G1, G2⟩ := good_slices (x := x) (P := P) (m := m) hch
  rcases child_cases a with rfl | rfl | ⟨n, s, rfl⟩
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
    refine (G1.mono (by omega)).congr ?_ fun w _ => ?_
    · rw [e1, (central_lengths A hp).1, hdd, ← (P874.central_split x hp).2.1]; rfl
    · rw [e2, (root_slots A hp w).1, hdd]; rfl
  · obtain ⟨pair, hp⟩ := cut_of hd
    have hdd : d = freshCaller x.2.1 pair.2 true := by simpa [mosaicCaller, hp, descendMosaicCaller] using hd.symm
    refine (G2.mono (by omega)).congr ?_ fun w _ => ?_
    · rw [e1, (central_lengths A hp).2, hdd, ← (P874.central_split x hp).2.2.1]; rfl
    · rw [e2, (root_slots A hp w).2, hdd]; rfl
  · have hn := named_parent ho
    obtain ⟨e, d', hd', he, hde, -⟩ := birth_data hd
    have hfree := free A S h0 (b := n) (s := s) .refl
    obtain ⟨i, r, hi, h1, h2⟩ := covered A S C (T := birthStep x n s + 1) hn (fun i u hi => by
        by_contra h
        exact hfree ⟨i, _, hi, .inr ⟨⟨u, rfl⟩, by omega⟩⟩) (by
        rintro ⟨b, s', i, r, -, hu, h⟩
        exact free A S h0 (hu.trans (.single ⟨s, rfl⟩)) ⟨i, r, h⟩) _ (Nat.lt_succ_self _)
    obtain ⟨hi0, ha, hk | hk⟩ := id hi
    · exfalso
      cases r <;> simp [MosaicRequest.isSweep] at hk
      subst ha
      exact hfree ⟨i, _, hi0, .inl ⟨⟨_, _, rfl⟩, h1, h2⟩⟩
    · obtain ⟨-, -, -, -, -, -, -, -, h3⟩ := jump_data A hi0 ha hk
      have hf : firstAt x P m (reqs c) i = birthStep x n s := by omega
      exact ((jump_change A hi0 ha hk).2 e (hf ▸ he)).congr (by rw [e1, hde]) fun w _ => by rw [e2, hde]

/-- **The disk of a terminal is good.** -/
theorem good_terminal (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) {i0 : ℕ} {a : S12.Address} {t0 : MosaicTime}
    (h0 : (reqs c)[i0]? = some (MosaicRequest.terminal a t0)) :
    Good c x P m ((reqs c).length + 2 + (reqs c).length) (siz x a (firstAt x P m (reqs c) i0))
      (rim x a (firstAt x P m (reqs c) i0)) := by
  refine walk A le_rfl (good_birth A S C h0) (covered A S C (named_of_occurs (occurs_terminal h0 .refl)) (fun i u hi => ?_) ?_)
    fun i r hi hlt => ?_
  · rw [terminal_unique A hi h0]
  · rintro ⟨b, s', i, r, -, hu, h⟩
    exact free A S h0 hu ⟨i, r, h⟩
  · obtain ⟨hi, ha, hk⟩ := hi
    have hne : i ≠ i0 := by
      rintro rfl
      obtain rfl := Option.some.inj (hi.symm.trans h0)
      simp [MosaicRequest.isSweep, MosaicRequest.isJump] at hk
    have hs := A.separate i r i0 _ hi h0 hne
    rw [firstAt_eq h0, lastAt_eq hi]
    unfold MosaicPiece.Separate at hs
    rw [request_eq, request_eq] at hs
    cases r <;> simp_all [MosaicRequest.isSweep, MosaicRequest.isJump, MosaicRequest.address]

/-- The row of a terminal. -/
theorem terminal_row (A : Adm x P (reqs c) m) (S : Sit x P (reqs c) m) (C : Clean x P (reqs c) m) {i0 : ℕ} {a : S12.Address} {t0 : MosaicTime}
    (h0 : (reqs c)[i0]? = some (MosaicRequest.terminal a t0)) : ∃ v, slotRowValue c.key x P m (.terminal i0) = some v ∧
      Good c x P m ((reqs c).length + 2 + (reqs c).length) v (countOf c.key.requests x P m (.terminal i0)) := by
  obtain ⟨z, hz, -⟩ := A.alive i0 a t0 h0
  have hz' : mosaicState x a (firstAt x P m (reqs c) i0) = some z := by rw [firstAt_eq h0]; exact hz
  have hg : (finiteMosaicPieces x P c.key.requests m)[i0]? = some (readMosaicPiece x P (reqs c) m i0 (.terminal a t0)) := by
    rw [pieces_get, pieceAt, h0]; rfl
  refine ⟨z.disk.filling.1, ?_, (good_terminal A S C h0).congr (siz_eq hz').symm fun w _ => ?_⟩
  · simp only [slotRowValue, hg, Option.bind_some, MosaicPiece.terminalDisk, MosaicPiece.terminalCell, hz, Option.map_some]
    split_ifs
    · rfl
    · exact congrArg some (congrArg Nat.cast (reroot_size _ _))
  · rw [rim_eq hz']
    simp [countOf, queryCount, hg, hz]

end CriticalFK.P1683
