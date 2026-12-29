import CriticalFK.P2119OneCallers

/-! P2119 (after P1971): all callers of the chart are twins under the two tapes; states, events, jumps and step numbers which the chart reads agree. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119.One
open I01 S03 S08 S48 P656 P659 P873 P1920
open P1302 (callers entered readsTarget stepCaller codeOf CallerCode setTape stopStep childStep targetIndex)
open P1596 (sideOf stepAddr sideRoot theCode code_some code_cut code_length mem_entered)
open H22 (Shows)

/-- The hypotheses of the piece. -/
structure Setting (c : FiniteChartCode) (N : ℕ) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (u : Seeds)
    (D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)) : Prop where
  whole : Good c P m x
  bit : x.2.2.2 = false
  aimed : Aimed c x
  inside : ∀ q, 0 < u q ∧ u q < 1
  cut : embeddedCut (markedLoop x) = some (D false, D true)
  shown : ∀ a ∈ callers c, Shown c N P m x (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) a

variable {N : ℕ}
variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample} {u : Seeds}
  {D : Bool → EmbeddedDisk (ST1.representative x.2.1.1.1)} (S : Setting c N P m x u D)

theorem take_down {A : Type*} {l l' : List A} {n k : ℕ} (h : l'.take n = l.take n) (hk : k ≤ n) : l'.take k = l.take k := by
  have := congrArg (List.take k) h
  rwa [List.take_take, List.take_take, min_eq_left hk] at this

theorem fresh_same {k : ℕ} {y : ST1.Sample (ST4.size k)} {u v : Seeds} (E : EmbeddedDisk (ST1.representative y.1)) (b : Bool)
    (h : (freshCaller (k:=k) (y,v) E b).sourceIndex = (freshCaller (k:=k) (y,u) E b).sourceIndex) :
    freshCaller (k:=k) (y,v) E b = freshCaller (k:=k) (y,u) E b :=
  congrArg (fun n => (⟨E, E.key, E.boundary.rotate n, E.boundary, n, true, b⟩ : FanCaller (ST1.representative y.1))) h

section
include S

theorem fresh_twin {a : S12.Address} (ha : a ∈ callers c) {E : EmbeddedDisk (ST1.representative x.2.1.1.1)} {b : Bool}
    (h1 : mosaicCaller x a = some (freshCaller x.2.1 E b))
    (h2 : mosaicCaller (setTape x u) a = some (freshCaller (setTape x u).2.1 E b))
    (h3 : stepCaller (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf a)) (stepAddr x a) = some (freshCaller (setTape x u).2.1 E b)) :
    Twin c x u D a (freshCaller x.2.1 E b) (freshCaller (setTape x u).2.1 E b) := by
  refine ⟨h1, h2, h3, rfl, rfl, fun h => ?_⟩
  have hm : (a,0) ∈ c.key.marks := h.resolve_left (by intro h; cases h)
  obtain ⟨f, g1, g2, -⟩ := S.shown a ha
  obtain rfl := Option.some.inj (h3.symm.trans g1)
  rw [code_some h1] at g2
  have g3 := congrArg CallerCode.source g2
  simp only [codeOf, hm, decide_true, true_and] at g3
  refine fresh_same (k := x.1) (y := x.2.1.1) (u := x.2.1.2) (v := u) E b ?_
  exact Option.some.inj ((ite_eq_left (show (freshCaller (setTape x u).2.1 E b).fresh = true from rfl)).symm.trans
    (g3.trans (ite_eq_left (show (freshCaller x.2.1 E b).fresh = true from rfl))))

/-- **All callers are twins.** -/
theorem twins (n : ℕ) : ∀ a ∈ callers c, a.length = n → ∃ d d', Twin c x u D a d d' := by
  have hx := S.whole
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha hn
  rcases P1311.address_cases a with rfl | rfl | ⟨b, s, rfl⟩
  · refine ⟨_, _, fresh_twin S ha (E := D false) (b := true) ?_ ?_ rfl⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, S.cut, rfl⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, S.cut, rfl⟩
  · refine ⟨_, _, fresh_twin S ha (E := D true) (b := true) ?_ ?_ (by rw [P1596.stepAddr_zero]; rfl)⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, S.cut, rfl⟩
    · exact Option.bind_eq_some_iff.2 ⟨_, S.cut, rfl⟩
  · have hbc := P1596.child_mem ha
    have hbl : b.length < n := by rw [← hn, child_length]; omega
    obtain ⟨d, d', T⟩ := ih _ hbl b hbc rfl
    have hbb := (P1598.birth_data hx.1 hbc T.old).1
    have hbl' : (poolBirth x b).length < n := lt_of_le_of_lt (by rw [P1598.birth_take, List.length_take]; exact min_le_right _ _) hbl
    obtain ⟨e, e', B⟩ := ih _ hbl' _ hbb rfl
    have hr : Shows c b (poolBirth x b) := .inl (by
      have := child_reads hx ha (P1596.child_ne b s).1 (P1596.child_ne b s).2
      rwa [P1596.child_drop] at this)
    have hdd := T.known hx hbc hr
    subst hdd
    have ht := T.trace hx S.bit S.aimed S.shown hbc B hr
    obtain ⟨z, hz⟩ := caller_some hx ha
    obtain ⟨d0, f, κ, ρ, l, v, h1, h2, h3, h4, h5, h6⟩ := P1404.child_read hz
    obtain rfl := Option.some.inj (T.old.symm.trans h1)
    have hstep : childStep x (child b s) = some l := by
      rw [P1596.child_step, h2]; simp [h3, h4]
    have hls : l + 1 ≤ stopStep c x P m b := entered_stop (mem_entered.2
      ⟨_, ha, ⟨(P1596.child_ne b s).1, (P1596.child_ne b s).2, P1596.child_drop b s⟩, hstep⟩)
    have e1 : mosaicTrace x b = callerTrace x.2.1 d' := by rw [mosaicTrace, T.old]; rfl
    have e2 : mosaicTrace (setTape x u) b = callerTrace (setTape x u).2.1 d' := by rw [mosaicTrace, T.new]; rfl
    have ht' : (mosaicTrace (setTape x u) b).take (l+1) = (mosaicTrace x b).take (l+1) := by
      rw [e1, e2]
      exact take_down (A := PeelEvent (ST1.representative x.2.1.1.1)) ht hls
    have hT := (List.getElem?_eq_some_iff.1 h5).1
    have hj' : (mosaicJumpIndices (setTape x u) b (palmBlue x) κ f)[ρ]? = some l :=
      P1404.pick_prefix (A := PeelEvent (ST1.representative x.2.1.1.1)) (fun o => match (o.map (·.step) : Option F14.Step) with
        | some (.bridge _ j) => !f ∧ (κ:ℝ) * palmBlue x < j
        | some (.face _ runs) => f ∧ (κ:ℝ) * palmBlue x < max runs.length runs.sum
        | none => false) ht' hT h4
    have he' : (mosaicTrace (setTape x u) b)[l]? = some v :=
      (List.getElem?_take_of_lt (Nat.lt_succ_self l)).symm.trans ((congrArg (·[l]?) ht').trans
        ((List.getElem?_take_of_lt (Nat.lt_succ_self l)).trans h5))
    have hnew : mosaicCaller (setTape x u) (child b s) = some (detachedCaller (setTape x u).2.1 d' v) := by
      rw [mosaicCaller_child, T.new]
      unfold descendMosaicCaller
      simp only [h2, bind, Option.bind, h3, ite_false]
      rw [← e2]
      change ((mosaicJumpIndices (setTape x u) b (palmBlue x) κ f)[ρ]?).bind _ = _
      rw [hj', Option.bind_some, he']
      rfl
    have hst : stepCaller (setTape x u).2.1 (sideRoot (setTape x u) D (sideOf (child b s))) (stepAddr x (child b s)) =
        some (detachedCaller (setTape x u).2.1 d' v) := by
      rw [P1596.stepAddr_child, P1596.side_child, hstep, P1596.step_append, T.step]
      rw [e2] at he'
      exact Option.bind_eq_some_iff.2 ⟨d', rfl, Option.bind_eq_some_iff.2 ⟨v, he', rfl⟩⟩
    rcases P1404.detached_cases (k := x.1) x.2.1.1 d' v with ⟨E, b', h⟩ | ⟨d1, h, -, -⟩
    · have k1 : detachedCaller x.2.1 d' v = freshCaller x.2.1 E b' := h x.2.1.2
      have k2 : detachedCaller (setTape x u).2.1 d' v = freshCaller (setTape x u).2.1 E b' := h u
      rw [k2] at hnew hst
      exact ⟨_, _, fresh_twin S ha (hz.trans (congrArg some (h6.trans k1))) hnew hst⟩
    · have k1 : detachedCaller x.2.1 d' v = d1 := h x.2.1.2
      have k2 : detachedCaller (setTape x u).2.1 d' v = d1 := h u
      rw [k2] at hnew hst
      exact ⟨d1, d1, hz.trans (congrArg some (h6.trans k1)), hnew, hst, rfl, rfl, fun _ => rfl⟩

theorem twin {a : S12.Address} (ha : a ∈ callers c) : ∃ d d', Twin c x u D a d d' := twins S _ a ha rfl

/-- All of a caller which is looked at. -/
theorem view {a : S12.Address} (ha : a ∈ callers c) (h : Shows c a (poolBirth x a)) : ∃ d, Twin c x u D a d d ∧
    targetIndex (setTape x u).2.1 d = targetIndex x.2.1 d ∧ d.target (setTape x u).2.1 = d.target x.2.1 ∧
    (mosaicTrace (setTape x u) a).take (stopStep c x P m a) = (mosaicTrace x a).take (stopStep c x P m a) := by
  obtain ⟨d, d', T⟩ := twin S ha
  obtain ⟨e, e', B⟩ := twin S (P1598.birth_data S.whole.1 ha T.old).1
  obtain rfl := T.known S.whole ha h
  obtain ⟨h1, h2⟩ := T.target S.whole S.aimed S.shown ha B h
  refine ⟨_, T, h1, h2, ?_⟩
  have h3 := T.trace S.whole S.bit S.aimed S.shown ha B h
  have e1 : mosaicTrace x a = callerTrace x.2.1 d' := by rw [mosaicTrace, T.old]; rfl
  have e2 : mosaicTrace (setTape x u) a = callerTrace (setTape x u).2.1 d' := by rw [mosaicTrace, T.new]; rfl
  rw [e1, e2]; exact h3

variable {a : S12.Address} (ha : a ∈ callers c) (h : Shows c a (poolBirth x a))
include ha h

theorem event_same {j : ℕ} (hj : j < stopStep c x P m a) : (mosaicTrace (setTape x u) a)[j]? = (mosaicTrace x a)[j]? := by
  obtain ⟨d, -, -, -, h1⟩ := view S ha h
  exact (List.getElem?_take_of_lt hj).symm.trans ((congrArg (·[j]?) h1).trans (List.getElem?_take_of_lt hj))

theorem state_same {j : ℕ} (hj : j ≤ stopStep c x P m a) : mosaicState (setTape x u) a j = mosaicState x a j := by
  obtain ⟨d, T, -, h1, -⟩ := view S ha h
  have h2 := fun i hi => event_same S ha h (j := i) hi
  unfold mosaicTrace at h2
  rw [T.old, T.new] at h2
  unfold mosaicState
  rw [T.old, T.new]
  simp only [bind, Option.bind]
  split_ifs with h0
  · exact congrArg (fun o : Option ℕ => some (PeelState.mk d.disk
      (frameAt d.disk.boundary d.sourceIndex (d.disk.boundary.idxOf (o.getD d.active))))) h1
  · exact congrArg (Option.map (PeelEvent.after (M := ST1.representative x.2.1.1.1))) (h2 _ (by omega))

theorem index_same {K : ℝ} {ε : ℚ} {f : Bool} {k l : ℕ} (hl : l < stopStep c x P m a)
    (h1 : (mosaicJumpIndices x a K ε f)[k]? = some l) : (mosaicJumpIndices (setTape x u) a K ε f)[k]? = some l := by
  obtain ⟨d, -, -, -, h2⟩ := view S ha h
  have h3 := take_down (A := PeelEvent (ST1.representative x.2.1.1.1)) h2 hl
  exact P1404.pick_prefix (A := PeelEvent (ST1.representative x.2.1.1.1)) (fun o => match (o.map (·.step) : Option F14.Step) with
      | some (.bridge _ j) => !f ∧ (ε:ℝ) * K < j
      | some (.face _ runs) => f ∧ (ε:ℝ) * K < max runs.length runs.sum
      | none => false) h3 (hl.trans_le (stop_le S.whole a)) h1

end

theorem child_same (S : Setting c N P m x u D) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    childStep (setTape x u) b = childStep x b := by
  obtain ⟨d, l, e, -, h3, -⟩ := child_some S.whole hb h1 h2
  have hl := entered_stop (P := P) (m := m) (mem_entered.2 ⟨b, hb, ⟨h1, h2, rfl⟩, h3⟩)
  rw [h3]
  have hr := child_reads S.whole hb h1 h2
  have hp := P1596.drop_mem hb h1 h2
  obtain ⟨s, hs⟩ := P1596.child_of h1 h2
  rw [hs, P1596.child_step] at h3 ⊢
  obtain ⟨q, hq, h3⟩ := Option.bind_eq_some_iff.1 h3
  refine Option.bind_eq_some_iff.2 ⟨q, hq, ?_⟩
  split_ifs at h3 ⊢ with h
  exact index_same S hp (.inl hr) hl h3

theorem entered_same (S : Setting c N P m x u D) (a : S12.Address) : entered c (setTape x u) a = entered c x a := by
  unfold entered
  refine List.filterMap_congr fun b hb => ?_
  split_ifs with h
  · exact child_same S hb h.1 h.2.1
  · rfl

/-- The jump of a request is seen. -/
theorem jump_seen (S : Setting c N P m x u D) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hr : r.isJump = true) : ∃ l, designatedStep x P (mosaicRequests c.key.requests) m r.address i = some l ∧
      (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).first = l ∧ l < stopStep c x P m r.address := by
  have hv := (P865.adm_of S.whole.1.1).valid i r hi
  obtain ⟨d, hd⟩ := P865.caller_of hv (by rintro ⟨_, _, rfl⟩; cases hr)
  obtain ⟨e, z, -, -, hl, -⟩ := P872.jump_read hd hr rfl hv
  have h1 := (P865.jump_step hi hr hv).1
  rw [P865.firstAt_eq hi] at h1
  have := last_stop (x := x) (P := P) (m := m) hi
  exact ⟨_, h1, rfl, by omega⟩

/-- A request which is no bare start and no slice of the central ring reads the target of its caller. -/
theorem request_reads {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (h1 : r ≠ .terminal r.address .start) (h2 : ∀ s t, r ≠ .central s t) : r.address ∈ callers c ∧ readsTarget c r.address :=
  have h : readsTarget c r.address := ⟨r, List.mem_of_getElem? hi, rfl, h1, h2⟩
  ⟨reads_mem h, h⟩

theorem designated_same (S : Setting c N P m x u D) {a : S12.Address} {j : ℕ}
    (h : (designatedStep x P (mosaicRequests c.key.requests) m a j).isSome) :
    designatedStep (setTape x u) P (mosaicRequests c.key.requests) m a j = designatedStep x P (mosaicRequests c.key.requests) m a j := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  have key : ∀ r ε f, (mosaicRequests c.key.requests)[j]? = some r → r.isJump = true → r.address = a →
      designatedStep x P (mosaicRequests c.key.requests) m a j = (mosaicJumpIndices x a P ε f)[m.2[j]?.getD 0]? →
      (mosaicJumpIndices (setTape x u) a P ε f)[m.2[j]?.getD 0]? = some l := by
    rintro r ε f hq hr rfl he
    obtain ⟨l', h1, -, h2⟩ := jump_seen S hq hr
    obtain rfl := Option.some.inj (h1.symm.trans hl)
    obtain ⟨h3, h4⟩ := request_reads hq (by intro h; rw [h] at hr; cases hr) (by intro s t h; rw [h] at hr; cases hr)
    exact index_same S h3 (.inl h4) h2 (he.symm.trans hl)
  rw [hl]
  cases hq : (mosaicRequests c.key.requests)[j]? with
  | none => simp [designatedStep, hq] at hl
  | some r =>
    cases r with
    | bridge b ε =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P (mosaicRequests c.key.requests) m a j = (mosaicJumpIndices y a P ε false)[m.2[j]?.getD 0]? := by
          intro y; simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε false hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | face b ε =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P (mosaicRequests c.key.requests) m a j = (mosaicJumpIndices y a P ε true)[m.2[j]?.getD 0]? := by
          intro y; simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε true hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | chunk b ε s r =>
      by_cases hb : b = a
      · have h1 : ∀ y : PalmSample, designatedStep y P (mosaicRequests c.key.requests) m a j = (mosaicJumpIndices y a P ε true)[m.2[j]?.getD 0]? := by
          intro y; simp only [designatedStep, hq, hb, ite_true]
        exact (h1 _).trans (key _ ε true hq rfl hb (h1 x))
      · simp [designatedStep, hq, hb] at hl
    | _ => simp [designatedStep, hq] at hl

theorem time_same (S : Setting c N P m x u D) {a : S12.Address} {t : MosaicTime} (h : ValidTime x P (mosaicRequests c.key.requests) m a t) :
    ValidTime (setTape x u) P (mosaicRequests c.key.requests) m a t ∧
      requestStep (setTape x u) P (mosaicRequests c.key.requests) m a t = requestStep x P (mosaicRequests c.key.requests) m a t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, h2, fun i hi => by rw [designated_same S (h3 i hi)]; exact h3 i hi⟩, ?_⟩
  cases t with
  | stop => exact absurd rfl h2
  | beforeJump i => simp only [requestStep, designated_same S (h3 i (.inl rfl))]
  | afterJump i => simp only [requestStep, designated_same S (h3 i (.inr rfl))]
  | _ => rfl

/-- A jump and the state before it. -/
theorem jump_same (S : Setting c N P m x u D) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests c.key.requests)[i]? = some r)
    (hr : r.isJump = true) {ε f k j e} (hj : mosaicJump x r.address P ε f k = some (j, e))
    (hf : (readMosaicPiece x P (mosaicRequests c.key.requests) m i r).first = j) :
    mosaicJump (setTape x u) r.address P ε f k = some (j, e) ∧ mosaicState (setTape x u) r.address j = mosaicState x r.address j := by
  obtain ⟨l, -, h1, h2⟩ := jump_seen S hi hr
  obtain rfl := hf.symm.trans h1
  obtain ⟨h3, h4⟩ := request_reads hi (by intro h; rw [h] at hr; cases hr) (by intro s t h; rw [h] at hr; cases hr)
  obtain ⟨j', h5, h⟩ := Option.bind_eq_some_iff.mp hj
  obtain ⟨e', h6, h⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj h
  exact ⟨Option.bind_eq_some_iff.2 ⟨_, index_same S h3 (.inl h4) h2 h5, Option.bind_eq_some_iff.2
    ⟨e, (event_same S h3 (.inl h4) h2).trans h6, rfl⟩⟩, state_same S h3 (.inl h4) h2.le⟩

end CriticalFK.P2119.One
