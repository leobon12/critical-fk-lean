import CriticalFK.P1514Cover
import CriticalFK.P1514Apart
import CriticalFK.P873Admissible

/-! P1514: **admissibility passes from one stage to another one with the same order of the listed steps.** -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1514
open I01 S03 P873 P872 P865

variable {x y : PalmSample} {P P' : ℝ} {q : MosaicRequests} {m : MosaicMarks}

theorem Sit.live (S : Sit x P q m) {n} (hn : Named q n) : Live x n := by
  obtain ⟨l, e, t, -, he, -⟩ := S.flag n hn .zero trivial
  obtain ⟨c, hc⟩ := S.caller hn
  have h0 := List.getElem?_eq_getElem (Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp he).1)
  obtain ⟨z, hz, hpe, -⟩ := step_data hc h0
  rw [P874.requestState_zero hc] at hz
  cases hz
  exact ⟨c, hc, P874.valid_pos hpe.1⟩

/-- Named callers with one physical disk have one name. -/
theorem names (S : Sit x P q m) (B : Births x q) {n n'} (hn : Named q n) (hn' : Named q n') {c d}
    (hc : mosaicCaller x n = some c) (hd : mosaicCaller x n' = some d) (hk : c.disk.key = d.disk.key) : n = n' := by
  rcases nest S B hn hn' with h | ⟨s, h⟩ | ⟨s, h⟩ | h
  · exact h
  · obtain ⟨e, c', hc', he, k, -⟩ := below_birth h hd
    exact (keyNe_of_misses (child_misses hc' he) k c d hc hd hk).elim
  · obtain ⟨e, c', hc', he, k, -⟩ := below_birth h hc
    exact (keyNe_of_misses (child_misses hc' he) k d c hd hc hk.symm).elim
  · exact (keyNe_of_disjoint (S.live hn) h c d hc hd hk).elim

theorem under_append {a : S12.Address} (ha : a ≠ []) (l : S12.Address) : Under a (a ++ l) := by
  induction l using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton l s ih => exact ih.tail ⟨s, by simp [child, ha]⟩

/-- All names on the way to a request are named. -/
theorem named_take {r : MosaicRequest} (hr : r ∈ q) (i : ℕ) : Named q (r.address.take i) := by
  by_cases h : r.address.take i = []
  · exact .inl h
  · have hu := under_append h (r.address.drop i)
    rw [List.take_append_drop] at hu
    refine .inr (.inr ⟨r, hr, ?_, hu⟩)
    rintro ⟨t, u, rfl⟩
    simp [MosaicRequest.address] at h

theorem terminal_alive (S : Sit x P q m) {i a t} (hi : q[i]? = some (.terminal a t)) :
    ∃ z, (readMosaicPiece x P q m i (.terminal a t)).after = some z ∧ 0 < z.disk.filling.1 := by
  have hn := named_of_occurs (occurs_of hi (by rintro ⟨_, _, h⟩; cases h))
  obtain ⟨c, hc⟩ := S.caller hn
  obtain ⟨l, e, -, h1, he, -⟩ := S.flag a hn (.first i) ⟨_, hi, rfl, .inr (.inr ⟨t, rfl⟩)⟩
  change firstAt x P m q i ≤ l at h1
  rw [firstAt_eq hi] at h1
  have h0 := List.getElem?_eq_getElem (h1.trans_lt (List.getElem?_eq_some_iff.mp he).1)
  obtain ⟨z, hz, hpe, -⟩ := step_data hc h0
  exact ⟨z, hz, P874.valid_pos hpe.1⟩

theorem instruction_same (i : ℕ) (r : MosaicRequest) :
    ((readMosaicPiece x P q m i r).instruction P m i).isTerminal = ((readMosaicPiece y P' q m i r).instruction P' m i).isTerminal ∧
    ((readMosaicPiece x P q m i r).instruction P m i).polygon = ((readMosaicPiece y P' q m i r).instruction P' m i).polygon := by
  cases r <;> simp [MosaicPiece.instruction, request_eq, S12.MosaicInstruction.isTerminal, S12.MosaicInstruction.polygon,
    MosaicPiece.polygon]

theorem reuse_same {h : ℕ} (H : (finiteMosaic x P h m).NoTerminalReuse) : (finiteMosaic y P' h m).NoTerminalReuse := by
  intro i j hi hj hij ht
  have hi' : i < (finiteMosaic x P h m).schedule.length := by simpa [finiteMosaic, finiteMosaicPieces] using hi
  have hj' : j < (finiteMosaic x P h m).schedule.length := by simpa [finiteMosaic, finiteMosaicPieces] using hj
  have := H i j hi' hj' hij
  simp only [finiteMosaic, finiteMosaicPieces, List.getElem_map, List.getElem_zipIdx, zero_add] at ht this ⊢
  rw [← (instruction_same (x := x) (P := P) i _).2, ← (instruction_same (x := x) (P := P) j _).2]
  exact this (by rw [(instruction_same (y := y) (P' := P') i _).1]; exact ht)

/-- **The finite transfer theorem.** -/
theorem admissible_of {h : ℕ} (H : finiteMosaicAdmissible x P h m) (Sx : Sit x P (mosaicRequests h) m)
    (Sy : Sit y P' (mosaicRequests h) m) (E : Same x P y P' (mosaicRequests h) m) (hT : 0 < F05.peelingTime P') :
    finiteMosaicAdmissible y P' h m := by
  have A := adm_of H
  have B := births_of Sx A.unique
  have hg : ∀ i (hi : i < (finiteMosaicPieces y P' h m).length), ∃ r, (mosaicRequests h)[i]? = some r ∧
      (finiteMosaicPieces y P' h m)[i] = readMosaicPiece y P' (mosaicRequests h) m i r := by
    intro i hi
    have h1 := List.getElem?_eq_getElem hi
    rw [pieces_get, pieceAt] at h1
    obtain ⟨r, hr, h2⟩ := Option.map_eq_some_iff.mp h1
    exact ⟨r, hr, h2.symm⟩
  have hm : ∀ p ∈ finiteMosaicPieces y P' h m, ∃ i r, (mosaicRequests h)[i]? = some r ∧
      p = readMosaicPiece y P' (mosaicRequests h) m i r := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    exact ⟨i, hg i hi⟩
  have hm' : ∀ i r, (mosaicRequests h)[i]? = some r →
      readMosaicPiece y P' (mosaicRequests h) m i r ∈ finiteMosaicPieces y P' h m := by
    intro i r hr
    exact List.mem_of_getElem? (i := i) (by rw [pieces_get, pieceAt, hr]; rfl)
  have pw : ∀ R : MosaicPiece y → MosaicPiece y → Prop, (∀ i r j s, (mosaicRequests h)[i]? = some r →
      (mosaicRequests h)[j]? = some s → i ≠ j → R (readMosaicPiece y P' (mosaicRequests h) m i r)
        (readMosaicPiece y P' (mosaicRequests h) m j s)) → (finiteMosaicPieces y P' h m).Pairwise R := by
    intro R hR
    refine List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_
    obtain ⟨r, hr, e1⟩ := hg i hi
    obtain ⟨s, hs, e2⟩ := hg j hj
    rw [e1, e2]
    exact hR i r j s hr hs hij.ne
  have hst := fun i r j s (hi : (mosaicRequests h)[i]? = some r) (hj : (mosaicRequests h)[j]? = some s) (hij : i ≠ j) =>
    apart_of_stuff (stuff_disj A Sx B Sy E hi hj hij)
  refine ⟨H.1, ?_, pw _ fun i r j s hi hj hij => separate_of Sx Sy E hi hj (A.separate i r j s hi hj hij), ?_, ?_,
    P874.finiteMosaic_ordered y P' h m, reuse_same H.2.2.2.2.2.2.1, H.2.2.2.2.2.2.2.1,
    ⟨pw _ fun i r j s hi hj hij => (hst i r j s hi hj hij).1, ?_, pw _ fun i r j s hi hj hij => (hst i r j s hi hj hij).2⟩, ?_⟩
  · intro p hp
    obtain ⟨i, r, hi, rfl⟩ := hm p hp
    exact Sy.valid i r hi
  · refine eq_univ_of_forall fun w => ?_
    obtain ⟨⟨t, s⟩, rfl⟩ := Quotient.exists_rep w
    obtain ⟨i, r, hi, hsub⟩ := cover_all A Sx B Sy E t
    exact mem_iUnion₂.mpr ⟨_, hm' i r hi, hsub ⟨s, rfl⟩⟩
  · intro op hop
    simp only [finiteMosaic, List.mem_map] at hop
    obtain ⟨⟨p, i⟩, hpi, rfl⟩ := hop
    obtain ⟨i', r, hi, rfl⟩ := hm p (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hpi))
    exact read_interior hT (Sy.valid i' r hi)
  · intro p hp a t hr
    obtain ⟨i, r, hi, rfl⟩ := hm p hp
    rw [request_eq] at hr
    subst hr
    exact terminal_alive Sy hi
  · intro r hr s hs i _ j _ c d hc hd hk
    exact names Sy (B.same E) (named_take hr i) (named_take hs j) hc hd hk

end CriticalFK.P1514
#print axioms CriticalFK.P1514.admissible_of
