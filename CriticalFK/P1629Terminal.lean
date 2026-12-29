import CriticalFK.P1629Walk

/-! P1629: terminal rows with the inner sides (after `P1683Cover`, `P1683`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P1629.Full
open I01 S03 P872 P873 P875 P1514 P1683
open P865 hiding reqs
variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {c : FiniteChartCode}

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


end CriticalFK.P1629.Full
