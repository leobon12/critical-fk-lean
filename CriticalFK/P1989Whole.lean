import CriticalFK.P1989Rings

/-! P1989: the terminals. A birth which is kept whole shows its rim from the root; a loose caller shows two arcs which end at its target, or, if it has
no allowed target, its rim with the root repeated. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1989
open I01 S08 P965 P873 P872 P865 P1514 P1649
open P1893 (Seen LooseSharp Loose)
open P1302 (callers readsTarget)
open P1981 (Env)

variable {c : FiniteChartCode} {Q : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {n : S12.Address}

/-- The first frame with the active slot at the root. -/
theorem frame_ports {B : List ℕ} {T : ℕ} (hT : T < B.length) {f : SlotFrame} (hf : f = frameAt B 0 T) :
    (f.active :: f.left.reverse ++ [f.target] = if T = 0 then B ++ [B[0]?.getD 0] else B.take (T + 1)) ∧
    f.active :: f.right.reverse = B[0]?.getD 0 :: (if T = 0 then [] else (B.drop (T + 1)).reverse) := by
  have hr : B.rotate (T % B.length) = B.drop T ++ B.take T := by rw [Nat.mod_eq_of_lt hT, List.rotate_eq_drop_append_take hT.le]
  obtain ⟨a, L, rfl⟩ : ∃ a L, B = a :: L := by
    cases B with
    | nil => simp at hT
    | cons a L => exact ⟨a, L, rfl⟩
  rcases T with - | T
  · subst hf
    simp [frameAt]
  · have hs : (0 + (a :: L).length - (T + 1) % (a :: L).length) % (a :: L).length = (a :: L).length - (T + 1) := by
      rw [Nat.mod_eq_of_lt hT, Nat.zero_add]; exact Nat.mod_eq_of_lt (by simp only [List.length_cons] at hT ⊢; omega)
    have hd : ((a :: L).drop (T + 1)).length = (a :: L).length - (T + 1) := List.length_drop
    have hT' : T < L.length := by simpa using hT
    have e : f = ⟨L[T]?.getD 0, a, (L.take T).reverse, (L.drop T).drop 1⟩ := by
      subst hf
      unfold frameAt
      dsimp only
      rw [hs, hr]
      congr 1
      · simp [hT']
      · rw [← hd, List.getElem?_append_right le_rfl]; simp
      · rw [← hd]
        have : ∀ (l l' : List ℕ), (l ++ l').drop (l.length + 1) = l'.drop 1 := fun l l' => by
          rw [List.drop_append]; simp
        rw [this]; simp
      · rw [← hd, List.take_left]; simp
    subst e
    constructor
    · simp only [List.reverse_reverse, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, List.take_succ_cons, List.cons_append, List.cons.injEq, true_and]
      rw [List.getElem?_eq_getElem hT', Option.getD_some, List.take_append_getElem]
    · simp [List.drop_drop]

/-- The caller, its boundary and the place of its target, at a loose caller. -/
theorem loose_data {P : ℝ} {m : MosaicMarks} {x : PalmSample} (D : P1893.Draft c P m x) (hn : n ∈ callers c) (hb : poolBirth x n ≠ n) :
    ∃ d, ∃ T : ℕ, mosaicCaller x n = some d ∧ d.fresh = false ∧ T < d.disk.boundary.length ∧ (T : ℤ) = targetAt x n ∧
      mosaicState x n 0 = some ⟨d.disk, frameAt d.disk.boundary 0 T⟩ := by
  obtain ⟨d, hd⟩ := P1981.caller D hn
  obtain ⟨h0, h1, h2⟩ := P1986.source_zero D hn hb
  have hf : d.fresh = false := by
    cases h : d.fresh with
    | false => rfl
    | true => exact absurd ((P1921.fresh_iff (P1986.st' D) hn hd).1 h) hb
  have hs : d.sourceIndex = 0 := by simpa [sourceAt, hd] using h0
  have hv := caller_valid d hd
  have hp : 0 < d.disk.boundary.length := by
    obtain ⟨d', l, e, -, -, -, h3⟩ := P1920.child_some (P1986.whole' D) hn h1 h2
    cases hd.symm.trans h3
    unfold detachedCaller at hf hv ⊢
    cases hst : e.step with
    | face => simp [hst, freshCaller] at hf
    | bridge =>
      simp only [hst] at hf hv ⊢
      split_ifs at hf hv ⊢ with h
      · simp [freshCaller] at hf
      · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ h
        exact List.length_pos_of_mem (hv.2.1 t ht)
  have hT : ((d.target x.2.1).getD d.active) ∈ d.disk.boundary := by
    cases ht : d.target x.2.1 with
    | some t => exact hv.2.1 t (P656.target_spec ht).1
    | none =>
      simp only [Option.getD_none, FanCaller.active, hs, List.getElem?_eq_getElem hp, Option.getD_some]
      exact List.getElem_mem hp
  refine ⟨d, d.disk.boundary.idxOf ((d.target x.2.1).getD d.active), hd, hf, List.idxOf_lt_length_iff.2 hT, by simp [targetAt, hd], ?_⟩
  rw [P874.requestState_zero hd, P874.start, hs]

/-- A list which stands on the rim, one slot after the other. -/
theorem reads_rim {x : PalmSample} {I : List ℕ} {A B : ℤ} (hl : I.length = (B - A).toNat)
    (h : ∀ (k : ℕ) w, I[k]? = some w → RimZ x n (A + k) w) : Reads I A B (RimZ x n) := by
  refine ⟨hl, fun k w hw w' => ⟨fun h' => ?_, fun e => e ▸ h k w hw⟩⟩
  obtain ⟨p, h1, d, h2, h3⟩ := h k w hw
  obtain ⟨p', h1', d', h2', h3'⟩ := h'
  cases h2.symm.trans h2'
  obtain rfl : p = p' := by omega
  exact Option.some.inj (h3.symm.trans h3')

theorem rimZ_at {x : PalmSample} {d} (hd : mosaicCaller x n = some d) {p : ℕ} {w : ℕ} (h : d.disk.boundary[p]? = some w) : RimZ x n p w := by
  have h1 := (List.getElem?_eq_some_iff.1 h).1
  have h2 := rim_length hd
  exact ⟨p, (Int.emod_eq_of_lt (by omega) (by omega)).symm, d, hd, h⟩

theorem rimZ_root {x : PalmSample} {d} (hd : mosaicCaller x n = some d) {w : ℕ} (h : d.disk.boundary[0]? = some w) : RimZ x n (rimLen x n) w :=
  ⟨0, by simp, d, hd, h⟩

theorem start_port {i : ℕ} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n .start)) (k j : ℕ) {z}
    (hz : mosaicState (X j) n 0 = some z) {d} (hd : mosaicCaller (X j) n = some d) :
    lab c Q M X i false k j = (((if d.fresh = true then [z.disk.boundary.zipIdx] else
        [(z.frame.active :: z.frame.left.reverse ++ [z.frame.target]).zipIdx, sideLabels z.frame .right])[k]?).getD []).map Prod.fst := by
  have h0 : requestStep (X j) (Q j) (mosaicRequests c.key.requests) (M j) n .start = 0 := rfl
  rw [lab, stop_ports hi k _ _ (z := z) (by rw [h0]; exact hz)]
  simp only [h0, hd, Option.map_some, Option.getD_some, true_and]

theorem rim_whole (C : Ctx c Q M X) (hn : n ∈ callers c) {I : ℕ → List ℕ} (h : ∀ j, ∃ d, mosaicCaller (X j) n = some d ∧ I j = d.disk.boundary) : Good c Q M X I := by
  refine Good.arc C hn (A := fun _ => 0) (B := fun j => rimLen (X j) n) (.inl (.const n 0)) (.inl (.rim n)) (.of_forall fun j => ⟨le_rfl, by omega, by omega⟩)
    (.of_forall fun j => ?_)
  obtain ⟨d, h1, h2⟩ := h j
  have h3 := rim_length h1
  rw [h2]
  refine reads_rim (by omega) fun k w hw => ?_
  rw [zero_add]; exact rimZ_at h1 hw

/-- **A caller which is kept whole.** -/
theorem whole (E : Env c Q M X) {i : ℕ} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n .start)) (k : ℕ) :
    Okay c Q M X (lab c Q M X i false k) := by
  have C := ctx_of E
  have hn : n ∈ callers c := P1981.mem_of hi
  by_cases hb : poolBirth (X 0) n = n
  · have e : ∀ j, ∃ d, mosaicCaller (X j) n = some d ∧ lab c Q M X i false k j = (([d.disk.boundary.zipIdx][k]?).getD []).map Prod.fst := fun j => by
      obtain ⟨d, hd⟩ := P1981.caller (E.draft j) hn
      obtain ⟨z, hz, hz'⟩ := P1648.zero_state hd
      have hf : d.fresh = true := (P1921.fresh_iff (P1986.st' (E.draft j)) hn hd).2 ((P1981.birth_eq E hn j).trans hb)
      exact ⟨d, hd, by rw [start_port hi k j hz hd, ite_eq_left hf, hz']⟩
    rcases k with - | k
    · exact (rim_whole C hn fun j => by obtain ⟨d, h1, h2⟩ := e j; exact ⟨d, h1, by rw [h2]; simp⟩).okay
    · exact (Good.nil.congr (.of_forall fun j => by obtain ⟨d, h1, h2⟩ := e j; rw [h2]; rfl)).okay
  have L : Loose c (X 0) n := ⟨hn, hb, P1981.whole_not (E.draft 0) hi⟩
  have e : ∀ j, ∃ d, ∃ T : ℕ, mosaicCaller (X j) n = some d ∧ T < d.disk.boundary.length ∧ (T : ℤ) = targetAt (X j) n ∧
      lab c Q M X i false 0 j = (if T = 0 then d.disk.boundary ++ [d.disk.boundary[0]?.getD 0] else d.disk.boundary.take (T + 1)) ∧
      lab c Q M X i false 1 j = d.disk.boundary[0]?.getD 0 :: (if T = 0 then [] else (d.disk.boundary.drop (T + 1)).reverse) ∧
      ∀ k, lab c Q M X i false (k + 2) j = [] := fun j => by
    obtain ⟨d, T, h1, h2, h3, h4, h5⟩ := loose_data (E.draft j) hn (by rw [P1981.birth_eq E hn j]; exact hb)
    obtain ⟨f1, f2⟩ := frame_ports h3 rfl
    refine ⟨d, T, h1, h3, h4, ?_, ?_, fun k => ?_⟩
    · rw [start_port hi 0 j h5 h1, ite_eq_right (by simp [h2]), ← f1]; exact List.zipIdx_map_fst _ _
    · rw [start_port hi 1 j h5 h1, ite_eq_right (by simp [h2]), ← f2]; exact List.zipIdx_map_fst _ _
    · rw [start_port hi (k + 2) j h5 h1, ite_eq_right (by simp [h2])]; rfl
  have hR : ∀ {j d}, mosaicCaller (X j) n = some d → (d.disk.boundary.length : ℤ) = rimLen (X j) n := fun h => rim_length h
  have root : ∀ {j d}, mosaicCaller (X j) n = some d → 0 < d.disk.boundary.length → d.disk.boundary[0]? = some (d.disk.boundary[0]?.getD 0) := fun _ h => by
    rw [List.getElem?_eq_getElem h]; rfl
  have hS : Settles fun j => targetAt (X j) n - 0 < 1 := sharp_settles (C.loose n L _ (.const n 0)) 1
  rcases k with - | - | k
  · rcases hS with h0 | h0
    · -- no allowed target
      choose d T e using e
      refine ((rim_whole C hn (I := fun j => (d j).disk.boundary) fun j => ⟨d j, (e j).1, rfl⟩).again (.of_forall fun j => ?_)).congr (h0.mono fun j h => ?_)
      · exact List.ne_nil_of_length_pos ((Nat.zero_le _).trans_lt (e j).2.1)
      · obtain ⟨h1, h2, h3, h4, -⟩ := e j
        rw [h4, ite_eq_left (by omega)]
        congr 1
        have := root h1 ((Nat.zero_le _).trans_lt h2)
        rw [List.head?_eq_getElem?, this]; rfl
    · refine (Good.arc C hn (A := fun _ => 0) (B := fun j => targetAt (X j) n + 1) (.inl (.const n 0)) (.inr ⟨L, 1, .of_forall fun _ => rfl⟩) ?_ ?_).okay
      · refine .of_forall fun j => ?_
        obtain ⟨d, T, h1, h2, h3, -⟩ := e j
        have := hR h1
        omega
      · refine h0.mono fun j h => ?_
        obtain ⟨d, T, h1, h2, h3, h4, -⟩ := e j
        rw [h4, ite_eq_right (by omega)]
        refine reads_rim (by rw [List.length_take]; omega) fun k w hw => ?_
        rw [zero_add]
        rw [List.getElem?_take] at hw
        split_ifs at hw
        exact rimZ_at h1 hw
  · rcases hS with h0 | h0
    · refine (Good.arc C hn (A := fun _ => 0) (B := fun j => 1) (.inl (.const n 0)) (.inl (.const n 1)) ?_ ?_).okay
      · refine .of_forall fun j => ?_
        obtain ⟨d, T, h1, h2, h3, -⟩ := e j
        have := hR h1
        omega
      · refine h0.mono fun j h => ?_
        obtain ⟨d, T, h1, h2, h3, -, h4, -⟩ := e j
        rw [h4, ite_eq_left (by omega)]
        refine reads_rim (by simp) fun k w hw => ?_
        have hk := (List.getElem?_eq_some_iff.1 hw).1
        obtain rfl : k = 0 := by simpa using hk
        obtain rfl : d.disk.boundary[0]?.getD 0 = w := by simpa using hw
        rw [zero_add]
        exact rimZ_at h1 (root h1 (by omega))
    · have K : Good c Q M X fun j => (lab c Q M X i false 1 j).reverse := by
        refine Good.arc C hn (A := fun j => targetAt (X j) n + 1) (B := fun j => rimLen (X j) n + 1) (.inr ⟨L, 1, .of_forall fun _ => rfl⟩)
          (.inl (seen_add (.rim n) 1)) ?_ ?_
        · refine .of_forall fun j => ?_
          obtain ⟨d, T, h1, h2, h3, -⟩ := e j
          have := hR h1
          omega
        · refine h0.mono fun j h => ?_
          obtain ⟨d, T, h1, h2, h3, -, h4, -⟩ := e j
          have h5 := hR h1
          rw [h4, ite_eq_right (by omega), List.reverse_cons, List.reverse_reverse]
          refine reads_rim (by simp only [List.length_append, List.length_drop, List.length_singleton]; omega) fun k w hw => ?_
          have hk := (List.getElem?_eq_some_iff.1 hw).1
          simp only [List.length_append, List.length_drop, List.length_singleton] at hk
          rw [List.getElem?_append] at hw
          split_ifs at hw with h6
          · rw [List.getElem?_drop] at hw
            rw [← h3]; exact_mod_cast rimZ_at h1 hw
          · rw [List.length_drop] at h6 hw
            obtain rfl : k = d.disk.boundary.length - (T + 1) := by omega
            obtain rfl : d.disk.boundary[0]?.getD 0 = w := by simpa using hw
            have := rimZ_root h1 (root h1 (by omega))
            convert this using 1
            omega
      exact (K.reverse.congr (.of_forall fun j => (List.reverse_reverse _).symm)).okay
  · exact (Good.nil.congr (.of_forall fun j => by obtain ⟨d, T, -, -, -, -, -, h⟩ := e j; exact h k)).okay

/-- **All terminals.** -/
theorem terminal (E : Env c Q M X) {i : ℕ} {t : MosaicTime} (hi : (mosaicRequests c.key.requests)[i]? = some (.terminal n t)) (k : ℕ) :
    Okay c Q M X (lab c Q M X i false k) := by
  by_cases ht : t = .start
  · subst ht; exact whole E hi k
  · refine (stop E (P1981.reads_stop hi ht) hi k (.of_forall fun j h => ?_)).okay
    have h1 : ValidTime (X j) (Q j) (mosaicRequests c.key.requests) (M j) n t ∧
        (t ≠ .start → 0 < (readMosaicPiece (X j) (Q j) (mosaicRequests c.key.requests) (M j) i (.terminal n t)).first) := (P1981.legal (E.draft j) hi).2.2.2
    exact (h1.2 ht).ne' h.1

end CriticalFK.P1989
