import CriticalFK.P2119Tree
import CriticalFK.P1920Plan

/-! P2119 (after P1971): one map, two tapes. If the second tape shows the same tree of callers, each caller of the chart is the same caller, unless it is a
birth whose source is not recorded; then it is the same disk and nobody looks at its steps. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119.One
open I01 S03 S08 S48 P656 P659 P873 P1920
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape stopStep childStep targetIndex)
open P1596 (sideOf stepAddr sideRoot theCode code_some code_cut code_length mem_entered)
open H22 (Shows)

variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds}

/-! Traces. -/
theorem trace_words {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} (L : ℕ) : ∀ (fuel : ℕ) (z : PeelState (ST1.representative y.1)),
    Located z.disk → ((peelTrace (k:=k) (y,v) fuel z).take L).map (·.step) = ((peelTrace (k:=k) (y,u) fuel z).take L).map (·.step) →
    (peelTrace (k:=k) (y,v) fuel z).take L = (peelTrace (k:=k) (y,u) fuel z).take L := by
  induction L with
  | zero => intros; simp
  | succ L ih =>
    intro fuel z hz h
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases hn : nextPeel (k:=k) (y,u) z with
      | none =>
        cases hn' : nextPeel (k:=k) (y,v) z with
        | none => simp [peelTrace, hn, hn']
        | some e' => simp [peelTrace, hn, hn'] at h
      | some e =>
        cases hn' : nextPeel (k:=k) (y,v) z with
        | none => simp [peelTrace, hn, hn'] at h
        | some e' =>
          simp only [peelTrace, hn, hn', List.take_succ_cons, List.map_cons, List.cons.injEq] at h ⊢
          obtain ⟨E, r, hr⟩ := P656.valid_rooted (x := (y,u)) (P656.nextPeel_some hn).1
          obtain rfl := P952.nextPeel_same hz hr hn' hn h.1
          exact ⟨rfl, ih fuel _ (event_located hz (P656.nextPeel_some hn)).2 h.2⟩

theorem caller_words {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {d : FanCaller (ST1.representative y.1)} (hd : Located d.disk)
    (ht : d.target (k:=k) (y,v) = d.target (k:=k) (y,u)) {L : ℕ}
    (h : ((callerTrace (k:=k) (y,v) d).take L).map (·.step) = ((callerTrace (k:=k) (y,u) d).take L).map (·.step)) :
    (callerTrace (k:=k) (y,v) d).take L = (callerTrace (k:=k) (y,u) d).take L := by
  unfold callerTrace at h ⊢
  rw [ht] at h ⊢
  cases hg : d.target (k:=k) (y,u) with
  | none => rfl
  | some t =>
    simp only [hg] at h ⊢
    exact trace_words L _ _ hd h

/-! The last seen step. -/
theorem last_stop {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r) :
    (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).last ≤ stopStep c x P m r.address :=
  P1302.le_foldr_max (List.mem_append.2 (.inl (List.mem_map.2 ⟨_, List.mem_filter.2
    ⟨List.mem_of_getElem? (P1302.piece_at hi), by rw [P865.request_eq]; simp⟩, rfl⟩)))

theorem entered_stop {a : S12.Address} {l : ℕ} (h : l ∈ entered c x a) : l + 1 ≤ stopStep c x P m a :=
  P1302.le_foldr_max (List.mem_append.2 (.inr (List.mem_map.2 ⟨l, h, rfl⟩)))

theorem stop_le (hx : Good c P m x) (a : S12.Address) : stopStep c x P m a ≤ (mosaicTrace x a).length := by
  rcases Nat.eq_zero_or_pos (stopStep c x P m a) with h | h
  · omega
  have hm : stopStep c x P m a ∈ _ := P1596.foldr_mem _ h
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, hp, hl⟩ := List.mem_map.1 hm
    obtain ⟨hp, ha⟩ := List.mem_filter.1 hp
    have ha : p.request.address = a := by simpa using ha
    obtain ⟨i, hi, he⟩ := P1302.piece_read hp
    rw [← hl, ← ha, he, P865.request_eq]
    refine P1404.last_le (P865.adm_of hx.1.1) hi ⟨?_, ?_⟩
    · rintro ⟨s, t, h1⟩
      rw [he, h1] at hl
      exact absurd hl (Nat.ne_of_lt h)
    · intro b h1
      rw [he, h1] at hl
      exact absurd hl (Nat.ne_of_lt h)
  · obtain ⟨l, hl, he⟩ := List.mem_map.1 hm
    obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h4⟩ := mem_entered.1 hl
    obtain ⟨d, l', e, h5, h6, h7, -⟩ := child_some hx hb h1 h2
    obtain rfl := Option.some.inj (h6.symm.trans h4)
    rw [mosaicTrace, h5, ← he]
    exact (List.getElem?_eq_some_iff.1 h7).1

/-! Entries of lists. -/
theorem at_cases {k : ℕ} (z : FiniteSample k) (d : FanCaller (ST1.representative z.1.1)) (j : ℕ) :
    (d.originalRim.length = 0 ∧ d.targetAt z j = none) ∨ ∃ t ∈ d.originalRim, d.targetAt z j = some t := by
  unfold FanCaller.targetAt cyclicSlot
  by_cases h : 0 < d.originalRim.length
  · refine .inr ⟨d.originalRim[⌊targetSeed z.2 d.poolKey j * d.originalRim.length⌋₊ % d.originalRim.length]'(Nat.mod_lt _ h), List.getElem_mem _, ?_⟩
    rw [dite_eq_left h]
    exact List.getElem?_eq_getElem _
  · exact .inl ⟨by omega, by rw [dite_eq_right h]; rfl⟩

theorem at_of_slot {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {d : FanCaller (ST1.representative y.1)} {j : ℕ}
    (h : ((d.targetAt (k:=k) (y,v) j).map d.originalRim.idxOf).getD 0 = ((d.targetAt (k:=k) (y,u) j).map d.originalRim.idxOf).getD 0) :
    d.targetAt (k:=k) (y,v) j = d.targetAt (k:=k) (y,u) j := by
  rcases at_cases (k:=k) (y,v) d j with ⟨h1, h2⟩ | ⟨t, h1, h2⟩ <;> rcases at_cases (k:=k) (y,u) d j with ⟨h3, h4⟩ | ⟨s, h3, h4⟩
  · rw [h2, h4]
  · rw [List.length_eq_zero_iff.1 h1] at h3; simp at h3
  · rw [List.length_eq_zero_iff.1 h3] at h1; simp at h1
  · rw [h2, h4] at h ⊢
    exact congrArg some ((List.idxOf_inj h1).1 h)

theorem slots_at {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {d : FanCaller (ST1.representative y.1)} {n : ℕ}
    (h : slotsOf (k:=k) (y,v) d n = slotsOf (k:=k) (y,u) d n) {j : ℕ} (hj : j < n) :
    d.targetAt (k:=k) (y,v) j = d.targetAt (k:=k) (y,u) j := by
  refine at_of_slot ?_
  have := congrArg (·[j]?) h
  simpa [slotsOf, List.getElem?_map, List.getElem?_range hj] using this

/-- The first allowed entry. -/
theorem target_first {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} {d : FanCaller (ST1.representative y.1)} {n : ℕ}
    (h : ∀ j < n, d.targetAt (k:=k) (y,v) j = d.targetAt (k:=k) (y,u) j)
    (hn : ∀ j, targetIndex (k:=k) (y,u) d = some j → j < n)
    (h0 : targetIndex (k:=k) (y,u) d = none → ¬ ∃ t ∈ d.eligible, t ≠ d.active) :
    targetIndex (k:=k) (y,v) d = targetIndex (k:=k) (y,u) d ∧ d.target (k:=k) (y,v) = d.target (k:=k) (y,u) := by
  by_cases h1 : ∃ j, ∃ t, d.targetAt (k:=k) (y,u) j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active
  · have h2 : targetIndex (k:=k) (y,u) d = some (Nat.find h1) := dite_eq_left h1
    have h3 := hn _ h2
    have h4 : ∃ j, ∃ t, d.targetAt (k:=k) (y,v) j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active := by
      obtain ⟨t, ht⟩ := Nat.find_spec h1
      exact ⟨_, t, (h _ h3).trans ht.1, ht.2⟩
    have h5 : Nat.find h4 = Nat.find h1 := by
      refine (Nat.find_eq_iff h4).2 ⟨?_, fun j hj => ?_⟩
      · rw [h _ h3]; exact Nat.find_spec h1
      · rw [h _ (hj.trans h3)]; exact Nat.find_min h1 hj
    have e1 : d.target (k:=k) (y,v) = d.targetAt (k:=k) (y,v) (Nat.find h4) := dite_eq_left h4
    have e2 : d.target (k:=k) (y,u) = d.targetAt (k:=k) (y,u) (Nat.find h1) := dite_eq_left h1
    refine ⟨((dite_eq_left h4 : targetIndex (k:=k) (y,v) d = some (Nat.find h4))).trans (by rw [h5, h2]), ?_⟩
    rw [e1, e2, h5, h _ h3]
  · have h2 : targetIndex (k:=k) (y,u) d = none := dite_eq_right h1
    have h4 : ¬ ∃ j, ∃ t, d.targetAt (k:=k) (y,v) j = some t ∧ t ∈ d.eligible ∧ t ≠ d.active :=
      fun ⟨_, t, _, h5⟩ => h0 h2 ⟨t, h5⟩
    exact ⟨(dite_eq_right h4 : targetIndex (k:=k) (y,v) d = none).trans h2.symm,
      (dite_eq_right h4 : d.target (k:=k) (y,v) = none).trans (dite_eq_right h1 : d.target (k:=k) (y,u) = none).symm⟩

/-! Which callers are looked at. -/
theorem shows_mark (hx : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) (h : Shows c a (poolBirth x a)) :
    (poolBirth x a, 0) ∈ c.key.marks := by
  rcases h with h | h
  · exact birth_mark hx.1 h
  · have hf : freshAt x a = false := by
      cases hf : freshAt x a with
      | false => rfl
      | true => exact absurd ((birth_iff hx ha).1 hf).symm h
    obtain ⟨h1, h2, h3⟩ := birth_up hx ha hf
    rw [h3]
    exact birth_mark hx.1 (child_reads hx ha h1 h2)

theorem index_shown {a : S12.Address} (ha : a ∈ callers c) (h : Shows c a (poolBirth x a)) {j : ℕ} (hj : targetPoolIndex x a = some j) :
    j < seen c N x (poolBirth x a) := by
  refine lt_of_lt_of_le ?_ poolLen_le_seen
  unfold H22.poolLen
  refine P1302.le_foldr_max (n := j + 1) (List.mem_filterMap.2 ⟨a, ha, ?_⟩)
  rw [ite_eq_left ⟨rfl, h⟩, hj]; rfl

/-- One disk; one caller, unless it is a birth without recorded source. -/
structure Twin (c : FiniteChartCode) (x : PalmSample) (u : Seeds) (D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)) (a : S12.Address)
    (d d' : FanCaller (ST1.representative x.2.1.1.1)) : Prop where
  old : mosaicCaller x a = some d
  new : mosaicCaller (setTape x u) a = some d'
  step : stepCaller (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) (stepAddr x a) = some d'
  disk : d'.disk = d.disk
  fresh : d'.fresh = d.fresh
  same : d.fresh = false ∨ (a,0) ∈ c.key.marks → d' = d

variable {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)}

/-- A caller which is looked at is the same caller. -/
theorem Twin.known (hx : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) {d d'} (T : Twin c x u D a d d')
    (h : Shows c a (poolBirth x a)) : d' = d := by
  refine T.same ?_
  cases hf : d.fresh with
  | false => exact .inl rfl
  | true =>
    have h1 := shows_mark hx ha h
    rw [(birth_iff hx ha).1 ((freshAt_eq T.old).trans hf)] at h1
    exact .inr h1

/-- Its target is the same. -/
theorem Twin.target (hx : Good c P m x) (hA : Aimed c x)
    (hS : ∀ a ∈ callers c, Shown c N P m x (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) a)
    {a : S12.Address} (ha : a ∈ callers c) {d d'} (T : Twin c x u D a d d') {e e'} (B : Twin c x u D (poolBirth x a) e e')
    (h : Shows c a (poolBirth x a)) : targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d ∧ d.target (setTape x u).2.1 = d.target x.2.1 := by
  obtain ⟨hb, E, s, h1, h2, h3⟩ := P1598.birth_data hx.1 ha T.old
  obtain rfl := Option.some.inj (B.old.symm.trans h1)
  have he : e' = freshCaller x.2.1 E s := B.same (.inr (shows_mark hx ha h))
  obtain ⟨f, g1, -, -, g4⟩ := hS _ hb
  obtain rfl := Option.some.inj (B.step.symm.trans g1)
  have hf : freshAt x (poolBirth x a) = true := freshAt_eq h1
  have g5 := g4 hf
  rw [he, poolOf, h1] at g5
  have key : ∀ (w : Seeds) j, d.targetAt (k := x.1) (x.2.1.1, w) j = (freshCaller x.2.1 E s).targetAt (k := x.1) (x.2.1.1, w) j := by
    intro w j
    unfold FanCaller.targetAt
    rw [h2, h3]; rfl
  refine target_first (k := x.1) (y := x.2.1.1) (u := x.2.1.2) (v := u) (n := seen c N x (poolBirth x a)) (fun j hj => ?_) (fun j hj => ?_) (fun h0 => ?_)
  · rw [key, key]
    exact slots_at (k := x.1) (y := x.2.1.1) (u := x.2.1.2) (v := u) g5 hj
  · exact index_shown ha h ((P1598.index_eq T.old).symm.trans hj)
  · intro h4
    have := hA a ha d T.old h4
    rw [← P1598.index_eq T.old, show targetIndex x.2.1 d = none from h0] at this
    cases this

/-- The seen steps are the same. -/
theorem Twin.trace (hx : Good c P m x) (hb : x.2.2.2 = false) (hA : Aimed c x)
    (hS : ∀ a ∈ callers c, Shown c N P m x (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) a)
    {a : S12.Address} (ha : a ∈ callers c) {d d'} (T : Twin c x u D a d d') {e e'} (B : Twin c x u D (poolBirth x a) e e')
    (h : Shows c a (poolBirth x a)) :
    (callerTrace (setTape x u).2.1 d).take (stopStep c x P m a) = (callerTrace x.2.1 d).take (stopStep c x P m a) := by
  have hT := (T.target hx hA hS ha B h).2
  have hd := T.known hx ha h
  obtain ⟨f, g1, g2, -⟩ := hS a ha
  obtain rfl := Option.some.inj (T.step.symm.trans g1)
  have hl : (theCode c x P m a).steps.length = stopStep c x P m a := by
    rw [code_some T.old, code_length]
    have := stop_le hx a
    rw [mosaicTrace, T.old] at this
    exact min_eq_left this
  rw [hl, hd, code_some T.old] at g2
  have g3 := congrArg (fun o : CallerCode => o.steps.map Prod.fst) g2
  refine caller_words (k := x.1) (y := x.2.1.1) (u := x.2.1.2) (v := u) (P1291.mosaic_good hb T.old).2 hT ?_
  have key : ∀ tr : List (PeelEvent (ST1.representative x.2.1.1.1)), ∀ E : List ℕ, (tr.zipIdx.map fun q =>
      (q.1.step, if q.2 ∈ E then (⟨0,S03.pointDisk⟩ : S08.Filling) else q.1.child.filling)).map Prod.fst = tr.map (·.step) := by
    intro tr E
    rw [List.map_map]
    refine List.ext_getElem? fun i => ?_
    simp only [List.getElem?_map, List.getElem?_zipIdx]
    cases tr[i]? <;> rfl
  exact (key _ _).symm.trans (g3.trans (key _ _))

end CriticalFK.P2119.One
