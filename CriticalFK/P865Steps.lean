import CriticalFK.P865Defs
import CriticalFK.P656Frame

/-! P865: the length ledger of one caller. Along a chain the lengths telescope; every step before
its end lies in a sweep of the chain or is a designated step of the chain. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P865
open I01 P873

/-- What is used of `finiteMosaicAdmissible` for one list of requests. -/
structure Fine (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) : Prop where
  valid : ∀ i r, q[i]? = some r → (readMosaicPiece x P q m i r).Valid P q m
  separate : ∀ i r j s, q[i]? = some r → q[j]? = some s → i ≠ j →
    (readMosaicPiece x P q m i r).Separate (readMosaicPiece x P q m j s)

theorem fine_of {x P h m} (H : finiteMosaicAdmissible x P h m) : Fine x P (mosaicRequests h) m := by
  have hg : ∀ i r, (mosaicRequests h)[i]? = some r →
      (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
    intro i r hr; rw [pieces_get, pieceAt, hr]; rfl
  refine ⟨fun i r hr => H.2.1 _ (List.mem_of_getElem? (hg i r hr)), ?_⟩
  have key : ∀ i r j s, (mosaicRequests h)[i]? = some r → (mosaicRequests h)[j]? = some s → i < j →
      (readMosaicPiece x P (mosaicRequests h) m i r).Separate
        (readMosaicPiece x P (mosaicRequests h) m j s) := by
    intro i r j s hr hs hij
    obtain ⟨hi, h1⟩ := List.getElem?_eq_some_iff.mp (hg i r hr)
    obtain ⟨hj, h2⟩ := List.getElem?_eq_some_iff.mp (hg j s hs)
    have := List.pairwise_iff_getElem.mp H.2.2.1 i j hi hj hij
    rwa [h1, h2] at this
  intro i r j s hr hs hij
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i r j s hr hs h
  · exact separate_symm (key j s i r hs hr h)

section
variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks} {a : S12.Address}

def len (x : PalmSample) (a : S12.Address) (l : ℕ) : ℤ :=
  ((mosaicState x a l).map fun z => (z.frame.lengths.left : ℤ) + z.frame.lengths.right).getD 0

def sweepAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (i : ℕ) : ℤ :=
  ((pieceAt x P m q i).map fun p => p.sideChange.1 + p.sideChange.2).getD 0

theorem firstAt_eq {i r} (h : q[i]? = some r) : firstAt x P m q i = (readMosaicPiece x P q m i r).first := by
  simp [firstAt, pieceAt, h]

theorem sweepAt_eq {i t u} (h : q[i]? = some (.sweep a t u)) :
    sweepAt x P m q i = len x a (requestStep x P q m a u) - len x a (requestStep x P q m a t) := by
  simp only [sweepAt, pieceAt, h, Option.map_some, Option.getD_some, MosaicPiece.sideChange,
    readMosaicPiece, MosaicRequest.address, len]
  cases mosaicState x a (requestStep x P q m a u) <;>
    cases mosaicState x a (requestStep x P q m a t) <;> simp <;> ring

/-- A valid jump request designates its step. -/
theorem jump_step {i r} (h : q[i]? = some r) (hr : r.isJump = true)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) :
    designatedStep x P q m r.address i = some (firstAt x P m q i) ∧
      ∃ e, (readMosaicPiece x P q m i r).events = [e] ∧
        (mosaicTrace x r.address)[firstAt x P m q i]? = some e := by
  rw [firstAt_eq h]
  have key : ∀ ε f k j e, mosaicJump x r.address P ε f k = some (j, e) →
      (mosaicJumpIndices x r.address P ε f)[k]? = some j ∧ (mosaicTrace x r.address)[j]? = some e := by
    intro ε f k j e h
    obtain ⟨j', h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨h1, h2⟩
  cases r with
  | bridge b ε =>
    cases hj : mosaicJump x b P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨h1, h2⟩ := key _ _ _ _ _ hj
      simp [readMosaicPiece, MosaicRequest.address, hj, designatedStep, h, h1] at *
      exact h2
  | face b ε =>
    cases hj : mosaicJump x b P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨h1, h2⟩ := key _ _ _ _ _ hj
      simp [readMosaicPiece, MosaicRequest.address, hj, designatedStep, h, h1] at *
      exact h2
  | chunk b ε t u =>
    cases hj : mosaicJump x b P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨h1, h2⟩ := key _ _ _ _ _ hj
      simp [readMosaicPiece, MosaicRequest.address, hj, designatedStep, h, h1] at *
      exact h2
  | _ => cases hr

def jumpAt (x : PalmSample) (P : ℝ) (m : MosaicMarks) (q : MosaicRequests) (a : S12.Address) (i : ℕ) : ℤ :=
  len x a (firstAt x P m q i + 1) - len x a (firstAt x P m q i)

/-- The ledger of a chain. -/
theorem chain_ledger (H : Fine x P q m) {t S J} (h : Chained q a t S J) :
    len x a (requestStep x P q m a t) = len x a 0 + (S.map (sweepAt x P m q)).sum +
      (J.map (jumpAt x P m q a)).sum ∧
    (∀ l < requestStep x P q m a t, (∃ i ∈ S, ∃ u v, q[i]? = some (.sweep a u v) ∧
        (readMosaicPiece x P q m i (.sweep a u v)).first ≤ l ∧
        l < (readMosaicPiece x P q m i (.sweep a u v)).last) ∨ ∃ i ∈ J, firstAt x P m q i = l) ∧
    (∀ i ∈ J, firstAt x P m q i < requestStep x P q m a t) ∧
    (J.map (firstAt x P m q)).Pairwise (· > ·) ∧
    (∀ i ∈ J, ∃ r, q[i]? = some r ∧ r.isJump = true ∧ r.address = a) ∧
    (requestStep x P q m a t = 0 → S = [] ∧ J = []) := by
  induction h with
  | nil => simp [requestStep]
  | @sweep t u S J i _ hi ih =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := ih
    have hlt : requestStep x P q m a t < requestStep x P q m a u := (H.valid i _ hi).2.2.2.2.2.1
    refine ⟨?_, fun l hl => ?_, fun j hj => (h3 j hj).trans hlt, h4, h5, fun h => by omega⟩
    · rw [List.map_cons, List.sum_cons, sweepAt_eq hi]; linarith
    · rcases Nat.lt_or_ge l (requestStep x P q m a t) with h | h
      · rcases h2 l h with ⟨j, hj, k⟩ | k
        · exact Or.inl ⟨j, List.mem_cons_of_mem _ hj, k⟩
        · exact Or.inr k
      · exact Or.inl ⟨i, List.mem_cons_self, t, u, hi, h, hl⟩
  | @jump S J i r _ hi hr ha ih =>
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := ih
    subst ha
    have hs := (jump_step hi hr (H.valid i r hi)).1
    have e1 : requestStep x P q m r.address (.beforeJump i) = firstAt x P m q i := by simp [requestStep, hs]
    have e2 : requestStep x P q m r.address (.afterJump i) = firstAt x P m q i + 1 := by simp [requestStep, hs]
    rw [e1] at h1 h2 h3
    rw [e2]
    refine ⟨?_, fun l hl => ?_, fun j hj => ?_, ?_, fun j hj => ?_, fun h => by omega⟩
    · rw [List.map_cons, List.sum_cons, jumpAt]; linarith
    · rcases Nat.lt_or_ge l (firstAt x P m q i) with h | h
      · rcases h2 l h with k | ⟨j, hj, k⟩
        · exact Or.inl k
        · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, k⟩
      · exact Or.inr ⟨i, List.mem_cons_self, by omega⟩
    · rcases List.mem_cons.mp hj with rfl | hj
      · omega
      · exact (h3 j hj).trans (Nat.lt_succ_self _)
    · rw [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy => ?_, h4⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
      exact h3 j hj
    · rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨r, hi, hr, rfl⟩
      · exact h5 j hj

/-- The change of the two lengths at one designated step. -/
theorem jumpAt_eq {c : FanCaller (ST1.representative x.2.1.1.1)} (hc : mosaicCaller x a = some c) {i e}
    (he : (mosaicTrace x a)[firstAt x P m q i]? = some e) :
    jumpAt x P m q a i = match e.step with
      | .bridge _ j => -(j : ℤ) - 2
      | .face _ runs => (runs.length : ℤ) - 2 := by
  obtain ⟨y, hy, hv⟩ := P874.request_event hc he
  have hl := hv.2.2.2.1
  simp only [jumpAt, len, P874.requestState_succ hc he, hy, Option.map_some, Option.getD_some]
  cases hs : e.step with
  | bridge s j =>
    rw [hs] at hl
    cases s <;> simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
      obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl <;>
      rw [← Option.some.inj hl] <;> dsimp only <;> omega
  | face s runs =>
    rw [hs] at hl
    cases s <;> simp only [S08.lengthStep, S08.SideLengths.get, S08.SideLengths.set] at hl <;>
      obtain ⟨hh, hl⟩ := Option.ite_none_right_eq_some.mp hl <;>
      rw [← Option.some.inj hl] <;> dsimp only <;> omega

theorem reroot_size {n : ℕ+} {M : ST1.Decorated n} (D : EmbeddedDisk M) (i : ℕ) :
    (D.rerootAt i).filling.1 = D.filling.1 := by
  unfold EmbeddedDisk.rerootAt; split <;> rfl

/-- The perimeter of a terminal: the disk at birth plus all changes of its chain. -/
theorem terminal_size (H : Fine x P q m) {i t S J} (hi : q[i]? = some (.terminal a t))
    (h : Chained q a t S J) : ∃ c D, mosaicCaller x a = some c ∧
      (readMosaicPiece x P q m i (.terminal a t)).terminalDisk = some D ∧
      (D.1 : ℤ) = c.disk.filling.1 + (S.map (sweepAt x P m q)).sum + (J.map (jumpAt x P m q a)).sum := by
  have hv := H.valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.2.1
  change mosaicState x a (requestStep x P q m a t) = some z at hz
  obtain ⟨c, hc⟩ : ∃ c, mosaicCaller x a = some c := by
    cases hc : mosaicCaller x a with
    | none => simp [mosaicState, hc] at hz
    | some c => exact ⟨c, rfl⟩
  obtain ⟨D, hD, hD'⟩ : ∃ D, (readMosaicPiece x P q m i (.terminal a t)).terminalDisk = some D ∧
      D.1 = z.disk.filling.1 := by
    have ha : (readMosaicPiece x P q m i (.terminal a t)).after = some z := hz
    simp only [MosaicPiece.terminalDisk, MosaicPiece.terminalCell, ha, Option.map_some]
    refine ⟨_, rfl, ?_⟩
    split_ifs
    · rfl
    · exact reroot_size _ _
  refine ⟨c, D, hc, hD, ?_⟩
  obtain ⟨h1, -, -, -, -, h6⟩ := chain_ledger H h
  rw [hD']
  rcases Nat.eq_zero_or_pos (requestStep x P q m a t) with h0 | h0
  · obtain ⟨rfl, rfl⟩ := h6 h0
    rw [h0, P874.requestState_zero hc] at hz
    cases hz
    simp [P874.start]
  · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hz' := hz
    rw [hl, P874.requestState_eq hc] at hz'
    simp only [P874.stateAt, Nat.succ_eq_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz'
    obtain ⟨y, -, hw⟩ := P874.request_event hc he
    obtain ⟨e0, he0⟩ : ∃ e0, (mosaicTrace x a)[0]? = some e0 :=
      ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp he).1; omega)⟩
    obtain ⟨y0, hy0, hw0⟩ := P874.request_event hc he0
    rw [P874.requestState_zero hc] at hy0
    cases hy0
    have p1 := P656.valid_perimeter hw.2.1
    have p0 := P656.valid_perimeter hw0.1
    simp only [len, hz, P874.requestState_zero hc, Option.map_some, Option.getD_some] at h1
    change c.disk.filling.1 = _ at p0
    simp only [S08.SideLengths.perimeter] at p0 p1
    rw [p1, p0]; push_cast; linarith

end
end CriticalFK.P865
