import CriticalFK.P1793Start

/-! P1793: `P1629.Gap10`, the consumer. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1793
open I01 S08 P872 P873 P1649 P1514 P866
open P865 (pieces_get pieceAt request_eq fine_of firstAt firstAt_eq isRing ring_jump adm_of Occurs)
open P1802 (Once once_nil once_arc once_back)
open P1684 (mem_values values_nodup)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {n : S12.Address} {l u h i v b y : ℕ} {r : MosaicRequest}
  {c : FiniteChartCode} {q : Row}

/-- A created interface has every label once, in every realization. -/
theorem source_once (hx : c.Realized x P m) (hcut : ∃ pair, embeddedCut (markedLoop x) = some pair) (i : ℕ) (hy : y = 0 ∨ y = 1) : Once (chartInterface x P c.key.requests m (i, true, y)) := by
  cases hi : (mosaicRequests c.key.requests)[i]? with
  | none =>
    have : chartInterface x P c.key.requests m (i, true, y) = [] := by simp only [chartInterface, pieces_get, pieceAt, hi, Option.map_none]
    rw [this]; exact once_nil
  | some r =>
  have hv := (adm_of hx.1).valid i r hi
  have nil : ∀ {S : List (ℕ × ℕ)}, S = [] → Once S := fun h => h ▸ once_nil
  by_cases hr : isRing r = true
  · rcases hy with rfl | rfl
    · intro v a a' g1 g2
      obtain ⟨H, z, e, s, runs, -, k2, -, k3, -, -, -, k4⟩ := outer_dep hi hr hv g1
      obtain ⟨-, z', e', s', runs', -, k2', -, k3', -, -, -, k4'⟩ := outer_dep hi hr hv g2
      cases k2.symm.trans k2'
      cases k3.symm.trans k3'
      have := k4.uniq H k4'
      split_ifs at this <;> omega
    · obtain ⟨z, e, s, runs, k1, -, k3, k4, k5, -, k8, -⟩ := P1648.face_read hi hr hv
      rw [k8]
      have hsum := ((P1645.step_lengths k1.1 k1.2).2 s runs k3).1
      have hall := (P1646.Gap5_of.2 _ _ _ z e s runs k1.1 k1.2 k3).2.1
      have hle := (P1648.inner_mono (facePanel x.2.1 z e) k5).trans hall.le
      exact once_back (P656.boundary_nodup _ (P1118.child_fit k1.2).injective) (by rw [P656.boundary_length, hsum]) (by split_ifs <;> omega)
  · cases r with
    | bridge a ε => exact nil (by rw [P1647.interface_eq x P hi]; simp [MosaicPiece.outputs, request_eq])
    | fresh a => exact nil (by rw [P1647.interface_eq x P hi]; simp [MosaicPiece.outputs, request_eq])
    | terminal a t => exact nil (by rw [P1647.interface_eq x P hi]; simp [MosaicPiece.outputs, request_eq])
    | face a ε => exact (hr rfl).elim
    | chunk a ε t u => exact (hr rfl).elim
    | sweep a t u =>
      intro v p p' g1 g2
      obtain ⟨H, z, w, s1, s2, s3, -⟩ := P1804.sweep_slot hi hv hy g1
      have key : ∀ {b}, (v, b) ∈ chartInterface x P c.key.requests m (i, true, y) → (v, b) ∈ sideLabels w.frame (sd y) := by
        intro b hb
        rw [P1647.interface_eq x P hi] at hb
        have ho : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).outputs = w.freshSides z.disk.boundary := by
          simp only [MosaicPiece.outputs, request_eq, show (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.sweep a t u)).before = some z from s1, s3]
        rw [ite_eq_left rfl, ho] at hb
        exact (fresh_mem hy hb).1
      exact_mod_cast (labels_dep s2 (key g1)).uniq H (labels_dep s2 (key g2))
    | central a b =>
      obtain ⟨pair, hp⟩ := hcut
      obtain ⟨l1, l2, l3, l4, -⟩ := P1648.central_read hi hv hp
      have hinj := P505.embeddedCut_injective _ hp
      rcases hy with rfl | rfl
      · rw [l3]
        refine once_arc (P656.boundary_nodup _ hinj.1) (fun r _ h => ?_) fun r r' _ _ _ _ h => h
        rw [P656.boundary_length, (P874.central_split _ hp).2.1]; exact h.trans_le l2
      · rw [l4]
        exact once_back (P656.boundary_nodup _ hinj.2) (by rw [P656.boundary_length, (P874.central_split _ hp).2.2.1])
          ((P1648.inner_mono _ l2).trans ((P1646.Gap5_of.1 x pair hp).2 ((Nat.zero_le _).trans_lt (l1.trans_le l2))).le)

/-- All branches between two ports of a row are rows (the proof of `P1802.branch_in`). -/
theorem branch_in (hq : q.In c) (hx : c.Realized x P m) {r : ℕ}
    (hr : r < (transportValues (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev).length) :
    (⟨q.source, q.consumer, q.rev, r⟩ : Row).In c := by
  obtain ⟨g, hg, h1, h2, h3, -⟩ := row_origin hq hx
  have hs : c.rows = c.groups.map fun g => (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup :=
    (congrArg FiniteChartCode.rows hx.2).symm
  have hm : (g.flatMap (pieceRows c.key.requests) ++ transportRows x P c.key.requests m g).dedup ∈ c.rows := by
    rw [hs]; exact List.mem_map_of_mem hg
  obtain ⟨b, hb, e⟩ := List.mem_iff_getElem.1 hm
  refine ⟨⟨b, hb⟩, .inl ?_⟩
  change _ ∈ c.rows[b]
  rw [e, List.mem_dedup, List.mem_append]
  right
  refine List.mem_flatMap.2 ⟨_, h1, List.mem_flatMap.2 ⟨_, h2, List.mem_flatMap.2 ⟨r, List.mem_range.2 (h3 ▸ hr), ?_⟩⟩⟩
  rw [← h3]; exact List.mem_cons_self

/-- The values of a row, in the numbering of the branches. -/
abbrev vals (c : FiniteChartCode) (q : Row) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : List ℤ :=
  transportValues (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev

/-- The order of two branches is the same in all realizations. -/
theorem order_same (hq : q.In c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i j : ℕ} {a b a' b' : ℤ}
    (h1 : (vals c q x P m)[i]? = some a) (h2 : (vals c q x P m)[j]? = some b) (h1' : (vals c q x' P' m')[i]? = some a') (h2' : (vals c q x' P' m')[j]? = some b')
    (hab : a < b) : a' < b' := by
  obtain ⟨_, -, hs, ht, hrev, -⟩ := row_origin hq hx
  obtain ⟨_, -, -, -, hrev', -⟩ := row_origin hq hx'
  obtain ⟨s1, s2⟩ := port_kind hs
  obtain ⟨t1, t2⟩ := port_kind ht
  obtain ⟨r1, hr1⟩ := P1804.source_req hq hx
  obtain ⟨r2, hr2, -⟩ := P1804.consumer_req hq hx
  have e := (congrArg FiniteChartCode.transports hx.2).trans (congrArg FiniteChartCode.transports hx'.2).symm
  have h := P1629.flat_inj e (q.source.1, true, q.source.2.2) (P1629.port_range (List.getElem?_eq_some_iff.1 hr1).1 true s2)
    (q.consumer.1, false, q.consumer.2.2) (P1629.port_range (List.getElem?_eq_some_iff.1 hr2).1 false t2)
  rw [show (q.source.1, true, q.source.2.2) = q.source by rw [← s1], show (q.consumer.1, false, q.consumer.2.2) = q.consumer by rw [← t1]] at h
  dsimp only at h
  rw [← hrev, ← hrev'] at h
  unfold transportSignature at h
  have rank : ∀ {k : ℕ} {z z' : ℤ}, (vals c q x P m)[k]? = some z → (vals c q x' P' m')[k]? = some z' →
      ((vals c q x P m).filter (· < z)).length = ((vals c q x' P' m').filter (· < z')).length := by
    intro k z z' g1 g2
    have := congrArg (·[k]?) h
    simp only [List.getElem?_map] at this
    rw [show (transportValues _ _ _)[k]? = some z from g1, show (transportValues _ _ _)[k]? = some z' from g2] at this
    exact congrArg Prod.fst (Option.some.inj this)
  have k1 := rank h1 h1'
  have k2 := rank h2 h2'
  by_contra hba
  have hba := not_lt.1 hba
  have mono : ((vals c q x' P' m').filter (· < b')).length ≤ ((vals c q x' P' m').filter (· < a')).length :=
    (List.monotone_filter_right _ fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega).length_le
  have strict : ((vals c q x P m).filter (· < a)).length < ((vals c q x P m).filter (· < b)).length := by
    have hsub : ((vals c q x P m).filter (· < a)).Sublist ((vals c q x P m).filter (· < b)) :=
      List.monotone_filter_right _ fun z hz => by simp only [decide_eq_true_eq] at hz ⊢; omega
    refine lt_of_le_of_ne hsub.length_le fun he => ?_
    have := hsub.eq_of_length he
    have hm : a ∈ (vals c q x P m).filter (· < b) := List.mem_filter.2 ⟨List.mem_of_getElem? h1, by simpa using hab⟩
    rw [← this] at hm
    simpa using (List.mem_filter.1 hm).2
  omega

/-- The value of a row, and its witness: at the consumer position 0 if the branch has a slot there. -/
theorem wit_data (hq : q.In c) (hx : c.Realized x P m) : (vals c q x P m)[q.branch]? = some (pairValue q.rev (wit c q x P m)) ∧
    ∀ w a, (w, a) ∈ chartInterface x P c.key.requests m q.source → (w, 0) ∈ chartInterface x P c.key.requests m q.consumer →
      (vals c q x P m)[q.branch]? = some (pairValue q.rev ((w, a), (w, 0))) → (wit c q x P m).2.2 = 0 := by
  obtain ⟨z, hz, -, hv⟩ := witness_exists (row_lt hq hx)
  have hw : wit c q x P m = z := by rw [wit, hz]; rfl
  refine ⟨by rw [hw]; exact hv, fun w a h1 h2 h3 => ?_⟩
  rw [hw]
  unfold P866.witness at hz
  have hm : ((w, a), (w, 0)) ∈ branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch := by
    unfold branchPairs
    rw [show (transportValues _ _ _)[q.branch]? = some _ from h3]
    refine List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨(w, a), h1, List.mem_map.2 ⟨(w, 0), List.mem_filter.2 ⟨h2, by simp⟩, rfl⟩⟩, by simp⟩
  cases hf : (branchPairs (chartInterface x P c.key.requests m q.source) (chartInterface x P c.key.requests m q.consumer) q.rev q.branch).find? fun z => z.2.2 = 0 with
  | none => exact absurd (List.find?_eq_none.1 hf _ hm) (by simp)
  | some z' =>
    simp only [hf, Option.some_or, Option.some.injEq] at hz
    rw [← hz]
    simpa using List.find?_some hf

/-- **Which of the two places of the slot 0 is read** is the same in all realizations. -/
theorem twice (hLi : Lifts c) (hq : q.In c) (hi : (reqs c)[q.consumer.1]? = some (.terminal n .start))
    (hf : ∀ x P m, c.Realized x P m → P866.freshAt x n = some false) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m')
    (h0 : rimPos x n (slot c q x P m) = 0) (hb : (wit c q x P m).2.2 ≠ 0) : rimPos x' n (slot c q x' P' m') = 0 ∧ (wit c q x' P' m').2.2 ≠ 0 := by
  have read := fun {q : Row} (hq : q.In c) (hi : (reqs c)[q.consumer.1]? = some (.terminal n .start)) {x P m} (hx : c.Realized x P m) =>
    let ⟨_, _, _, h1, h2, h3⟩ := row_consumer hq hx
    And.intro h1 (And.intro h2 (And.intro h3 (And.intro (start_read hx hi (hf x P m hx) h2 h3) (start_rim hx hi h2 h3))))
  obtain ⟨o1, y1, c1, ⟨p1, p2, p3, p4, p5⟩, -⟩ := read hq hi hx
  have hport : q.consumer = (q.consumer.1, false, q.consumer.2.2) := by rw [← o1]
  rw [← hport] at c1 p4 p5
  have hs := (P1804.row_slot hq hx).1
  have hzero := p4 h0
  -- the row of the smaller value
  have hm : pairValue q.rev ((slot c q x P m, (wit c q x P m).1.2), (slot c q x P m, 0)) ∈ vals c q x P m :=
    mem_values.2 ⟨_, _, _, hs, hzero, by simp [pairValue]⟩
  obtain ⟨r1, hr1⟩ := List.mem_iff_getElem?.1 hm
  let q1 : Row := ⟨q.source, q.consumer, q.rev, r1⟩
  have hq1 : q1.In c := branch_in hq hx (List.getElem?_eq_some_iff.1 hr1).1
  have w1 : (wit c q1 x P m).2.2 = 0 := (wit_data hq1 hx).2 _ _ hs hzero hr1
  obtain ⟨-, -, c2, ⟨-, t2, t3, t4, t5⟩, -⟩ := read hq1 hi hx
  have z1 : rimPos x n (slot c q1 x P m) = 0 := by
    rcases y1 with h | h
    · rcases t2 h with h' | h' <;> omega
    · rcases t3 h with h' | h' <;> omega
  -- in the other realization
  obtain ⟨-, -, -, ⟨-, -, -, -, u5⟩, u6⟩ := read hq hi hx'
  obtain ⟨-, -, -, ⟨-, -, -, -, v5⟩, v6⟩ := read hq1 hi hx'
  rw [show (q1.consumer.1, false, q1.consumer.2.2) = q.consumer from hport.symm] at t5 v5
  rw [← hport] at u5
  have e1 := u5.1 ((hLi q hq _ _ _ _ _ _ hx hx').head.1 (p5.2 h0))
  have e2 := v5.1 ((hLi q1 hq1 _ _ _ _ _ _ hx hx').head.1 (t5.2 z1))
  refine ⟨e1, fun hb' => ?_⟩
  have hslot : slot c q1 x' P' m' = slot c q x' P' m' := by
    have : (rim x' n).idxOf (slot c q1 x' P' m') = (rim x' n).idxOf (slot c q x' P' m') := by
      have := e2.trans e1.symm
      unfold rimPos at this
      exact_mod_cast this
    exact (List.idxOf_inj v6).1 this
  obtain ⟨d, hd, -⟩ := P1804.caller_of_rim u6
  have s1 := (P1804.row_slot hq hx').1
  have s2 := (P1804.row_slot hq1 hx').1
  rw [hslot] at s2
  obtain ⟨_, -, hsp, -⟩ := row_origin hq hx
  obtain ⟨g1, g2⟩ := port_kind hsp
  have ha := source_once hx' (P865.cut_of hd) q.source.1 g2
  rw [show (q.source.1, true, q.source.2.2) = q.source by rw [← g1]] at ha
  have hpos : (wit c q1 x' P' m').1.2 = (wit c q x' P' m').1.2 := ha _ _ _ s2 s1
  have := order_same hq hx hx' hr1 (wit_data hq hx).1 (wit_data hq1 hx').1 (wit_data hq hx').1 (by
    simp only [pairValue]
    have : (0 : ℤ) < (wit c q x P m).2.2 := by omega
    push_cast; linarith)
  simp only [pairValue, hpos, hb'] at this
  push_cast at this
  have : (0 : ℤ) ≤ (wit c q1 x' P' m').2.2 := by positivity
  linarith

/-- First half of `Gap10`, for a terminal at `.start`. -/
theorem rim_start (hSS : StartSafe c) (hS : Steady c) (hLi : Lifts c) (hL : Ledger c) (hq : q.In c)
    (hi : (reqs c)[q.consumer.1]? = some (.terminal (q.address c) .start)) :
    AffineOn c fun x P m => consumerPos c q x P m - rimPos x (q.address c) (slot c q x P m) := by
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  have hK : Known c (q.address c) := ⟨_, List.mem_of_getElem? hi, List.prefix_rfl⟩
  obtain ⟨d0, hd0⟩ := P865.caller_of ((adm_of hx0.1).valid _ _ hi) (by rintro ⟨_, _, h⟩; cases h)
  have fr0 : P866.freshAt x0 (q.address c) = some d0.fresh := by
    unfold P866.freshAt; rw [show mosaicCaller x0 (q.address c) = some d0 from hd0]; rfl
  have fr : ∀ x P m, c.Realized x P m → P866.freshAt x (q.address c) = some d0.fresh := fun x P m hx =>
    ((hS.1 _ _ _ _ _ _ hx0 hx).fresh _ hK).symm.trans fr0
  cases hfd : d0.fresh with
  | true =>
    rw [hfd] at fr
    refine (AffineOn.const 0).congr fun x P m hx => ?_
    obtain ⟨-, -, -, h1, h2, h3⟩ := row_consumer hq hx
    rw [show (q.consumer.1, false, q.consumer.2.2) = q.consumer by rw [← h1], hSS q hq x P m hx _ hi (fr x P m hx)] at h3
    rcases h2 with h2 | h2
    · rw [ite_eq_left h2] at h3
      have h4 := List.mk_mem_zipIdx_iff_getElem?.1 h3
      obtain ⟨d, hd, hm⟩ := P1804.caller_of_rim (List.mem_of_getElem? h4)
      rw [P1804.rim_eq hd] at h4
      rw [(P1805.rim_place ⟨d, hd, h4⟩).2]
      simp [consumerPos, sgn, h2]
    · rw [h2, ite_eq_right one_ne_zero] at h3; exact (List.not_mem_nil h3).elim
  | false =>
    rw [hfd] at fr
    have read := fun x P m (hx : c.Realized x P m) =>
      let ⟨_, _, _, _, h2, h3⟩ := row_consumer hq hx
      And.intro h2 (start_read hx hi (fr x P m hx) h2 h3)
    have hR := hL.perimeter _ hK
    obtain ⟨y1, p1, p2, p3, -, p5⟩ := read x0 P0 m0 hx0
    have hport : (q.consumer.1, false, q.consumer.2.2) = q.consumer := by
      obtain ⟨-, -, -, h1, -⟩ := row_consumer hq hx0; rw [← h1]
    rw [hport] at p5
    by_cases h0 : rimPos x0 (q.address c) (slot c q x0 P0 m0) = 0
    · have h0' : ∀ x P m, c.Realized x P m → rimPos x (q.address c) (slot c q x P m) = 0 := fun x P m hx => by
        obtain ⟨-, -, -, -, -, k5⟩ := read x P m hx
        rw [hport] at k5
        exact k5.1 ((hLi q hq _ _ _ _ _ _ hx0 hx).head.1 (p5.2 h0))
      by_cases hb : (wit c q x0 P0 m0).2.2 = 0
      · refine (AffineOn.const 0).congr fun x P m hx => ?_
        have : (wit c q x P m).2.2 = 0 := by
          by_contra h
          exact (twice hLi hq hi fr hx hx0 (h0' x P m hx) h).2 hb
        simp [consumerPos, this, h0' x P m hx]
      · refine hR.congr fun x P m hx => ?_
        have h1 := (twice hLi hq hi fr hx0 hx h0 hb).2
        obtain ⟨-, k1, k2, k3, -⟩ := read x P m hx
        have h2 := h0' x P m hx
        rcases y1 with y1 | y1
        · rcases k2 y1 with h | h
          · omega
          · simp [consumerPos, sgn, y1, h2, h.1]
        · rcases k3 y1 with h | h <;> omega
    · have h0' : ∀ x P m, c.Realized x P m → rimPos x (q.address c) (slot c q x P m) ≠ 0 := fun x P m hx h => by
        obtain ⟨-, -, -, -, -, k5⟩ := read x P m hx
        rw [hport] at k5
        exact h0 (p5.1 ((hLi q hq _ _ _ _ _ _ hx0 hx).head.2 (k5.2 h)))
      rcases y1 with y1 | y1
      · refine (AffineOn.const 0).congr fun x P m hx => ?_
        obtain ⟨-, k1, k2, k3, -⟩ := read x P m hx
        rcases k2 y1 with h | h
        · simp [consumerPos, sgn, y1, h]
        · exact (h0' x P m hx h.2).elim
      · refine hR.neg.congr fun x P m hx => ?_
        obtain ⟨-, k1, k2, k3, -⟩ := read x P m hx
        rcases k3 y1 with h | h
        · exact (h0' x P m hx h.2).elim
        · simp only [consumerPos, sgn, y1, one_ne_zero, ite_false, h.1]; ring

/-- **`P1629.Gap10`.** -/
theorem Gap10_of : CriticalFK.P1629.Gap10 := by
  intro c _ hSS hS hLi hL q hq
  refine ⟨fun hon => ?_, fun hoff => second_half hS hLi hL hq hoff⟩
  by_cases hex : ∃ x P m, c.Realized x P m
  swap
  · exact .empty (fun x P m h => hex ⟨x, P, m, h⟩) _
  obtain ⟨x0, P0, m0, hx0⟩ := hex
  obtain ⟨r, hr, ha, -⟩ := row_consumer hq hx0
  by_cases h0 : ∃ a, r = .terminal a .start
  · obtain ⟨a, rfl⟩ := h0
    obtain rfl : a = q.address c := ha
    exact rim_start hSS hS hLi hL hq hr
  · exact rim_moving hLi hL hq hr (fun a h => h0 ⟨a, h⟩) hon

end CriticalFK.P1793
#print axioms CriticalFK.P1793.Gap10_of
