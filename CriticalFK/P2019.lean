import CriticalFK.P2019Rim
import CriticalFK.P1925Plan

/-! P2019. **The code over smooth places** (`P1925.Gap6`). The targets of the loose callers move one caller at a time and one slot at a time; such a step
changes the two lists of this caller at the target end only. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2019
open I01
open P1893 (Draft Loose wholeInputs ifaceWith codeFrom codeAt)
open P1751 (requests)
open P1302 (callers)
open P1925

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {a : S12.Address}

/-! ## The code reads the ports and the transports -/

theorem code_congr {key : SlotChartKey} {groups : List (List ℕ)} {I I' : BoundaryPort → List (ℕ × ℕ)}
    (h1 : portSignature ((chartPorts key.requests true ++ chartPorts key.requests false).map fun q => (I' q).map Prod.fst) =
      portSignature ((chartPorts key.requests true ++ chartPorts key.requests false).map fun q => (I q).map Prod.fst))
    (h2 : ∀ i j k l : ℕ, k < 2 → l < 2 → transportReversed (I' (i, true, k)) (I' (j, false, l)) = transportReversed (I (i, true, k)) (I (j, false, l)) ∧
      transportValues (I' (i, true, k)) (I' (j, false, l)) (transportReversed (I (i, true, k)) (I (j, false, l))) =
        transportValues (I (i, true, k)) (I (j, false, l)) (transportReversed (I (i, true, k)) (I (j, false, l)))) :
    codeFrom key groups I' = codeFrom key groups I := by
  have pp : ∀ {i : ℕ} {b : Bool} {q : BoundaryPort}, q ∈ piecePorts i b → ∃ k < 2, q = (i, b, k) := by
    intro i b q hq
    simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  have cp : ∀ {L : List ℕ} {b : Bool} {q : BoundaryPort}, q ∈ L.flatMap (piecePorts · b) → ∃ i, ∃ k < 2, q = (i, b, k) := by
    intro L b q hq
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hq
    exact ⟨i, pp hi⟩
  have key2 : ∀ {L L' : List ℕ} {s t : BoundaryPort}, s ∈ L.flatMap (piecePorts · true) → t ∈ L'.flatMap (piecePorts · false) →
      transportReversed (I' s) (I' t) = transportReversed (I s) (I t) ∧ transportValues (I' s) (I' t) (transportReversed (I s) (I t)) =
        transportValues (I s) (I t) (transportReversed (I s) (I t)) := by
    intro L L' s t hs ht
    obtain ⟨i, k, hk, rfl⟩ := cp hs
    obtain ⟨j, l, hl, rfl⟩ := cp ht
    exact h2 i j k l hk hl
  unfold codeFrom
  congr 1
  · rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun s hs => List.map_congr_left fun t ht => ?_
    obtain ⟨e1, e2⟩ := key2 hs ht
    rw [e1]; unfold transportSignature; rw [e2]
  · refine List.map_congr_left fun g _ => ?_
    congr 2
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun s hs => ?_
    rw [List.flatMap_def, List.flatMap_def]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    obtain ⟨e1, e2⟩ := key2 hs ht
    rw [e1, e2]

/-! ## The interfaces with new targets -/

theorem with_out (T : S12.Address → ℕ) (i k : ℕ) : ifaceWith c P m x T (i, true, k) = chartInterface x P c.key.requests m (i, true, k) := by
  unfold ifaceWith
  split
  · exact ite_eq_right (by simp)
  · rfl

theorem with_loose (T : S12.Address → ℕ) {i : ℕ} (hi : (requests c)[i]? = some (.terminal a .start)) (ha : Loose c x a) (k : ℕ) :
    ifaceWith c P m x T (i, false, k) = ((wholeInputs x a (T a))[k]?).getD [] := by
  unfold ifaceWith
  dsimp only
  rw [hi]
  exact ite_eq_left ⟨rfl, ha⟩

theorem with_firm (T : S12.Address → ℕ) {i : ℕ} (hi : ∀ a, (requests c)[i]? = some (.terminal a .start) → ¬ Loose c x a) (k : ℕ) :
    ifaceWith c P m x T (i, false, k) = chartInterface x P c.key.requests m (i, false, k) := by
  unfold ifaceWith
  split
  · next a h => exact ite_eq_right fun h' => hi a h h'.2
  · rfl

theorem mem_ports {h i k : ℕ} {b : Bool} (hi : i < (mosaicRequests h).length) (hk : k < 2) : ((i, b, k) : BoundaryPort) ∈ chartPorts h b := by
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · simp [piecePorts]
  · simp [piecePorts]

theorem ports_mem {h : ℕ} {b : Bool} {q : BoundaryPort} (hq : q ∈ chartPorts h b) : ∃ i k, k < 2 ∧ q = (i, b, k) := by
  obtain ⟨i, -, hq⟩ := List.mem_flatMap.1 hq
  simp only [piecePorts, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact ⟨i, 0, by omega, rfl⟩
  · exact ⟨i, 1, by omega, rfl⟩

/-! ## One caller, one slot -/

theorem one_step (D : Draft c P m x) {C : ℕ} (hC : FewArcs c P m x C) (ha : Loose c x a) {τ τ' : S12.Address → ℕ} (hf : Fits c x τ)
    (h0 : ∀ b, b ≠ a → τ' b = τ b) (h1 : τ' a = τ a + 1)
    (hs : ∀ w, Rough c P m x (poolBirth x a) w → w + (C + 10) < τ a ∨ τ a + 1 + (C + 10) < w) : codeWith c P m x τ' = codeWith c P m x τ := by
  obtain ⟨e, he⟩ := P1981.caller D ha.1
  obtain ⟨T, i1, i2, may, t1, t2, st⟩ := rim_near D ha he (hf a ha) hs
  have hB : e.disk.boundary.Nodup := P656.boundary_nodup _ (P1118.mosaicCaller_fit he).injective
  set B := e.disk.boundary with hBdef
  obtain ⟨m1, m2, -⟩ := may_slot (hf a ha) he
  obtain ⟨m1', m2', -⟩ := may_slot may he
  have w1 := (whole_eq D ha he m1 m2).1
  have w2 := (whole_eq D ha he m1' m2').1
  rw [i1, ← hBdef] at w1
  rw [i2, ← hBdef] at w2
  -- firm interfaces near T
  have firm : ∀ q, FirmPort c x q → Neat (chartInterface x P c.key.requests m q) → ∃ up, Runs (chartInterface x P c.key.requests m q) B T C up :=
    fun q hq hI => firm_runs hC ha he hB t1 t2 hq hI (st q hq)
  have other : ∀ b, Loose c x b → b ≠ a → ∀ (k : ℕ) (z : ℕ), z ∈ (((wholeInputs x b (slotAt x (poolBirth x b) (τ b)))[k]?).getD []).map Prod.fst → z ∉ B := by
    intro b hb hba k z hz
    obtain ⟨f, hf'⟩ := P1981.caller D hb.1
    obtain ⟨n1, n2, -⟩ := may_slot (hf b hb) hf'
    rw [(whole_eq D hb hf' n1 n2).1] at hz
    have hp : 0 < f.disk.boundary.length := List.length_pos_of_mem n1
    refine rims_apart D hb ha hba hf' he ?_
    rcases k with - | - | k
    · simp only [List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst] at hz; exact mem_near hz
    · simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst] at hz; exact mem_far hp hz
    · simp at hz
  have hne := fun {p q : ℕ} (hp : p < B.length) (hq : q < B.length) (h : p ≠ q) => mt (at_inj hB hp hq) h
  unfold codeWith
  refine code_congr ?_ ?_
  · -- the ports
    refine signature_same (u := at' B T) (v := at' B (T + 1)) (y := at' B (T + 2)) (hne (by omega) (by omega) (by omega)) (hne (by omega) (by omega) (by omega))
      (hne (by omega) (by omega) (by omega)) fun q hq => ?_
    have nil : Move (at' B T) (at' B (T + 1)) (at' B (T + 2)) (([] : List (ℕ × ℕ)).map Prod.fst) (([] : List (ℕ × ℕ)).map Prod.fst) :=
      .off (by simp) (by simp) (by simp)
    have hq0 := hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨i, k, hk, rfl⟩ := ports_mem hq
      rw [with_out, with_out]
      by_cases hl : ∃ b, (requests c)[i]? = some (.terminal b .start)
      · obtain ⟨b, hb⟩ := hl
        rw [stop_out hb]; exact nil
      · have hq : FirmPort c x (i, true, k) := ⟨hq0, fun b hb => (hl ⟨b, hb⟩).elim⟩
        obtain ⟨up, R⟩ := firm _ hq (out_neat D i k)
        exact firm_move (out_neat D i k) (fun p g1 g2 => R.near p (by omega) (by omega)) (by omega)
    · obtain ⟨i, k, hk, rfl⟩ := ports_mem hq
      by_cases hl : ∃ b, (requests c)[i]? = some (.terminal b .start) ∧ Loose c x b
      · obtain ⟨b, hb, hb'⟩ := hl
        rw [with_loose _ hb hb', with_loose _ hb hb']
        by_cases hba : b = a
        · subst hba
          rw [h1, w1, w2]
          obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
          · simp only [List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst]
            exact near_move hB (by omega) (by omega)
          · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, List.zipIdx_map_fst]
            exact far_move hB (by omega) (by omega)
        · rw [h0 b hba]
          exact .off (fun h => other b hb' hba k _ h (at_mem (by omega))) (fun h => other b hb' hba k _ h (at_mem (by omega)))
            (fun h => other b hb' hba k _ h (at_mem (by omega)))
      · have hl : ∀ b, (requests c)[i]? = some (.terminal b .start) → ¬ Loose c x b := fun b h1 h2 => hl ⟨b, h1, h2⟩
        rw [with_firm _ hl, with_firm _ hl]
        have hq : FirmPort c x (i, false, k) := ⟨hq0, hl⟩
        rcases in_neat D i k hl with hI | hI
        · obtain ⟨up, R⟩ := firm _ hq hI
          exact firm_move hI (fun p g1 g2 => R.near p (by omega) (by omega)) (by omega)
        · exact zero_move hI fun p g1 g2 => st _ hq p (by omega) (by omega)
  · -- the transports
    intro i j k l hk hl
    rw [with_out, with_out]
    by_cases hj : ∃ b, (requests c)[j]? = some (.terminal b .start) ∧ Loose c x b
    swap
    · have hj : ∀ b, (requests c)[j]? = some (.terminal b .start) → ¬ Loose c x b := fun b h1 h2 => hj ⟨b, h1, h2⟩
      rw [with_firm _ hj, with_firm _ hj]; exact ⟨rfl, rfl⟩
    obtain ⟨b, hb, hb'⟩ := hj
    rw [with_loose _ hb hb', with_loose _ hb hb']
    by_cases hba : b = a
    swap
    · rw [h0 b hba]; exact ⟨rfl, rfl⟩
    subst hba
    rw [h1, w1, w2]
    have hI := out_neat D i k
    by_cases hi : i < (requests c).length ∧ ∀ d, (requests c)[i]? ≠ some (.terminal d .start)
    · have hq : FirmPort c x (i, true, k) := ⟨List.mem_append_left _ (mem_ports hi.1 hk), fun d hd => (hi.2 d hd).elim⟩
      obtain ⟨up, R⟩ := firm _ hq hI
      obtain rfl | rfl : l = 0 ∨ l = 1 := by omega
      · exact near_transport hI hB t1 (by omega) R
      · exact far_transport hI hB t1 (by omega) R
    · have hnil : chartInterface x P c.key.requests m (i, true, k) = [] := by
        by_cases hd : ∃ d, (requests c)[i]? = some (.terminal d .start)
        · obtain ⟨d, hd⟩ := hd; exact stop_out hd k
        · push Not at hd
          exact port_none (List.getElem?_eq_none (by by_contra h; exact hi ⟨by omega, hd⟩)) _ _
      rw [hnil]; exact ⟨rfl, rfl⟩

/-! ## Many slots, many callers -/

theorem code_loose {τ τ' : S12.Address → ℕ} (h : ∀ a, Loose c x a → τ' a = τ a) : codeWith c P m x τ' = codeWith c P m x τ := by
  have e : ifaceWith c P m x (fun a => slotAt x (poolBirth x a) (τ' a)) = ifaceWith c P m x fun a => slotAt x (poolBirth x a) (τ a) := by
    funext q
    unfold ifaceWith
    split
    · next a _ =>
      split_ifs with hl
      · dsimp only; rw [h a hl.2]
      · rfl
    · rfl
  unfold codeWith; rw [e]

theorem up_steps (D : Draft c P m x) {C : ℕ} (hC : FewArcs c P m x C) (ha : Loose c x a) (n : ℕ) : ∀ {τ τ' : S12.Address → ℕ}, Fits c x τ →
    (∀ b, b ≠ a → τ' b = τ b) → τ' a = τ a + n → (∀ w, Rough c P m x (poolBirth x a) w → w + (C + 10) < τ a ∨ τ a + n + (C + 10) < w) →
    codeWith c P m x τ' = codeWith c P m x τ := by
  induction n with
  | zero =>
    intro τ τ' _ h0 h1 _
    exact code_loose fun b _ => by
      by_cases h : b = a
      · subst h; exact h1
      · exact h0 b h
  | succ n ih =>
    intro τ τ' hf h0 h1 hs
    let σ : S12.Address → ℕ := fun b => if b = a then τ a + 1 else τ b
    have s0 : ∀ b, b ≠ a → σ b = τ b := fun b h => ite_eq_right h
    have s1 : σ a = τ a + 1 := ite_eq_left rfl
    have hs' : ∀ w, Rough c P m x (poolBirth x a) w → w + (C + 10) < τ a ∨ τ a + 1 + (C + 10) < w := fun w hw => (hs w hw).imp id fun h => by omega
    have hσ : Fits c x σ := by
      intro b hb
      by_cases h : b = a
      · subst h
        obtain ⟨e, he⟩ := P1981.caller D hb.1
        obtain ⟨T, -, -, h2, -⟩ := rim_near D hb he (hf b hb) hs'
        rw [s1]; exact h2
      · rw [s0 b h]; exact hf b hb
    refine (ih hσ (fun b h => (h0 b h).trans (s0 b h).symm) (by rw [h1, s1]; omega) fun w hw => ?_).trans (one_step D hC ha hf s0 s1 hs')
    rw [s1]
    rcases hs w hw with h | h
    · exact .inl (by omega)
    · exact .inr (by omega)

theorem one_caller (D : Draft c P m x) {C : ℕ} (hC : FewArcs c P m x C) (ha : Loose c x a) {τ τ' : S12.Address → ℕ} (hf : Fits c x τ) (hf' : Fits c x τ')
    (h0 : ∀ b, b ≠ a → τ' b = τ b)
    (hs : ∀ w, Rough c P m x (poolBirth x a) w → w + (C + 10) < min (τ a) (τ' a) ∨ max (τ a) (τ' a) + (C + 10) < w) :
    codeWith c P m x τ' = codeWith c P m x τ := by
  rcases le_total (τ a) (τ' a) with h | h
  · rw [min_eq_left h, max_eq_right h] at hs
    exact up_steps D hC ha (τ' a - τ a) hf h0 (by omega) fun w hw => by rw [show τ a + (τ' a - τ a) = τ' a by omega]; exact hs w hw
  · rw [min_eq_right h, max_eq_left h] at hs
    exact (up_steps D hC ha (τ a - τ' a) hf' (fun b hb => (h0 b hb).symm) (by omega) fun w hw => by
      rw [show τ' a + (τ a - τ' a) = τ a by omega]; exact hs w hw).symm

/-- **The code over smooth places.** -/
theorem smooth : Smooth := by
  intro c _ C
  refine ⟨C + 10, fun P _ m x D _ hC τ τ' hf hf' hs => ?_⟩
  have key : ∀ L : List S12.Address, codeWith c P m x (fun a => if a ∈ L then τ' a else τ a) = codeWith c P m x τ := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      refine Eq.trans ?_ ih
      have fit : ∀ L : List S12.Address, Fits c x fun a => if a ∈ L then τ' a else τ a := fun L b hb => by
        dsimp only
        split_ifs
        · exact hf' b hb
        · exact hf b hb
      have off : ∀ b, b ≠ a → (if b ∈ a :: L then τ' b else τ b) = if b ∈ L then τ' b else τ b := fun b h => by simp [h]
      by_cases ha : Loose c x a
      swap
      · exact code_loose fun b hb => off b fun h => ha (h ▸ hb)
      by_cases hm : a ∈ L
      · refine code_loose fun b _ => ?_
        by_cases h : b = a
        · subst h; simp [hm]
        · exact off b h
      refine one_caller D hC ha (fit L) (fit (a :: L)) off ?_
      simpa [hm] using hs a ha
  refine (key (callers c)).symm.trans (code_loose fun a ha => ?_)
  exact ite_eq_left ha.1

theorem Gap6_of : CriticalFK.P1925.Gap6 := smooth

end CriticalFK.P2019
#print axioms CriticalFK.P2019.Gap6_of
