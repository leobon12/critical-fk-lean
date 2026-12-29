import CriticalFK.P1920Whole

/-! P1920: a caller of a whole chart which makes a step, or has a child in the chart, has a recorded target; and a birth with a
recorded target has a recorded source. So the only numbers which a chart uses without recording them are later entries of
target lists. (`read_caller`, `index_some` follow P1923Birth.) -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1920
open I01 S03 P656 P659 P873 P872
open P1302 (callers entered readsTarget stopStep childStep targetIndex)
open P1596 (theCode code_some code_length mem_entered)

variable {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

theorem read_steps (hx : c.Realized x P m) {a : S12.Address} (h : readsTarget c a) :
    ∃ d, mosaicCaller x a = some d ∧ mosaicTrace x a ≠ [] := by
  obtain ⟨q, hq, hqa, h1, h2⟩ := h
  have hstep : ∀ q ∈ mosaicRequests c.key.requests, q.address = a → q ≠ .terminal a .start → (∀ t u, q ≠ .central t u) →
      (∀ b, q ≠ .fresh b) → mosaicTrace x a ≠ [] := by
    intro q hq hqa h1 h2 h3
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
    have hp : readMosaicPiece x P (mosaicRequests c.key.requests) m i q ∈ finiteMosaicPieces x P c.key.requests m :=
      List.mem_of_getElem? (P1302.piece_at (x := x) (P := P) (m := m) hi)
    have hr := P562.readMosaicPiece_request x P (mosaicRequests c.key.requests) m i q
    have hv := hx.1.2.1 _ hp
    by_cases hs : q.isSweep = true
    · have := P1302.sweep_facts hx.1 hp (by rw [hr]; exact hs)
      rw [hr, hqa] at this
      intro h0; rw [h0] at this; simp only [List.length_nil] at this; omega
    by_cases hj : q.isJump = true
    · obtain ⟨e, -, -, h4, -⟩ := P1302.jump_facts hx.1 hp (by rw [hr]; exact hj)
      rw [hr, hqa] at h4
      intro h0; rw [h0] at h4; simp at h4
    cases q with
    | terminal b t =>
      obtain rfl : b = a := hqa
      obtain ⟨-, -, h4, h5⟩ := hv
      have h6 : 0 < requestStep x P (mosaicRequests c.key.requests) m b t := h5.2 fun ht => h1 (by rw [ht])
      change (mosaicState x b (requestStep x P (mosaicRequests c.key.requests) m b t)).isSome = true at h4
      intro h0
      unfold mosaicState at h4
      unfold mosaicTrace at h0
      cases hd : mosaicCaller x b with
      | none => simp [hd] at h4
      | some d => simp [hd] at h0; simp [hd, h0, h6.ne'] at h4
    | central t u => exact absurd rfl (h2 t u)
    | fresh b => exact absurd rfl (h3 b)
    | _ => simp_all [MosaicRequest.isSweep, MosaicRequest.isJump]
  have ht : mosaicTrace x a ≠ [] := by
    by_cases hf : ∃ b, q = .fresh b
    · obtain ⟨b, rfl⟩ := hf
      obtain rfl : b = a := hqa
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hq
      have hp : readMosaicPiece x P (mosaicRequests c.key.requests) m i (.fresh b) ∈ finiteMosaicPieces x P c.key.requests m :=
        List.mem_of_getElem? (P1302.piece_at (x := x) (P := P) (m := m) hi)
      obtain ⟨-, -, -, -, -, -, -, -, r, hr, k1, k2, k3, k4⟩ := hx.1.2.1 _ hp
      refine hstep r hr k1 k3 k4 fun b' hb' => k2 ?_
      subst hb'
      exact congrArg MosaicRequest.fresh k1
    · exact hstep q hq hqa h1 h2 fun b hb => hf ⟨b, hb⟩
  cases hd : mosaicCaller x a with
  | none => simp [mosaicTrace, hd] at ht
  | some d => exact ⟨d, rfl, ht⟩

theorem index_some (hx : c.Realized x P m) {a : S12.Address} (h : readsTarget c a) : ∃ j, targetPoolIndex x a = some j := by
  obtain ⟨d, hd, ht⟩ := read_steps hx h
  have h1 : (d.target x.2.1).isSome := by
    cases h2 : d.target x.2.1 with
    | none => simp [mosaicTrace, hd, callerTrace, h2] at ht
    | some t => rfl
  unfold FanCaller.target at h1
  split_ifs at h1 with h3
  · unfold targetPoolIndex
    rw [hd]
    exact ⟨_, dite_eq_left h3⟩
  · simp at h1

theorem reads_mem {a : S12.Address} (h : readsTarget c a) : a ∈ callers c := by
  obtain ⟨q, hq, rfl, -⟩ := h
  exact List.mem_dedup.2 (List.mem_flatMap.2 ⟨q, hq, P1302.self_ancestor _⟩)

theorem birth_mark (hx : c.Realized x P m) {a : S12.Address} (h : readsTarget c a) : (poolBirth x a, 0) ∈ c.key.marks := by
  rw [P1598.marks_eq hx]
  obtain ⟨q, hq, rfl, h1, h2⟩ := h
  refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨q, hq, ?_⟩)
  have h3 : (poolBirth x q.address, 0) ∈ callerMarkKeys x q.address := by simp [callerMarkKeys]
  cases q with
  | terminal a t => cases t <;> simp_all [MosaicRequest.address]
  | central t u => exact absurd rfl (h2 t u)
  | _ => exact h3

/-- A disk with a child in the chart is not kept whole. -/
theorem kept_childless (hx : H22.Whole c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0])
    (ht : MosaicRequest.terminal b.dropLast .start ∈ mosaicRequests c.key.requests) : False := by
  have A := P865.adm_of hx.1.1
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ht
  obtain ⟨t, ht'⟩ := hx.2.2.1.1 b hb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 ht'
  obtain ⟨d, l, e, h3, h4, h5, h6⟩ := child_some hx hb h1 h2
  have hij : i ≠ j := by
    rintro rfl
    have := Option.some.inj (hi.symm.trans hj)
    simp only [MosaicRequest.terminal.injEq] at this
    have := congrArg List.length this.1
    rw [List.length_dropLast] at this
    have := List.length_pos_of_ne_nil h1
    omega
  obtain ⟨z, hz, hp⟩ := A.alive j b t hj
  have hz' : mosaicState x b (requestStep x P (mosaicRequests c.key.requests) m b t) = some z := hz
  obtain ⟨v, hv⟩ : ∃ v, v ∈ range z.disk.dart := by
    obtain ⟨_, -, u, -, -⟩ := (boundary_mem _).1 (List.mem_of_getElem? (boundary_get z.disk hp))
    exact ⟨_, u, rfl⟩
  have k1 : v ∈ nameDarts x b := st_sub h6 _ ⟨z, hz', hv⟩
  rw [P865.nameDarts_eq h6, P505.detachedCaller_disk] at k1
  have h5' : (mosaicTrace x b.dropLast)[l]? = some e := by rw [mosaicTrace, h3]; exact h5
  have k2 := st_sub h3 l (at_sub l (child_at h3 h5' k1))
  refine Set.disjoint_left.1 (A.apart i _ j _ hi hj hij).1 ?_ (show v ∈ ((readMosaicPiece x P (mosaicRequests c.key.requests) m j
    (.terminal b t)).after.map fun z => range z.disk.dart).getD ∅ by rw [hz]; exact hv)
  have k3 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal b.dropLast .start)).after =
    mosaicState x b.dropLast 0 := rfl
  change v ∈ ((readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal b.dropLast .start)).after.map
    fun z => range z.disk.dart).getD ∅
  rw [k3, P874.requestState_zero h3]
  rw [P865.nameDarts_eq h3] at k2
  exact k2

theorem child_reads (hx : H22.Whole c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    readsTarget c b.dropLast := by
  obtain ⟨t, ht⟩ := hx.2.2.1.1 _ (P1596.drop_mem hb h1 h2)
  refine ⟨_, ht, rfl, ?_, fun _ _ h => by cases h⟩
  intro h
  rw [h] at ht
  exact kept_childless hx hb h1 h2 ht

/-- A caller with a seen step has a recorded target. -/
theorem step_reads (hx : H22.Whole c P m x) {a : S12.Address} (h : 0 < stopStep c x P m a) : readsTarget c a := by
  have hm : stopStep c x P m a ∈ _ := P1596.foldr_mem _ h
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨p, hp, hl⟩ := List.mem_map.1 hm
    obtain ⟨hp, ha⟩ := List.mem_filter.1 hp
    have ha : p.request.address = a := by simpa using ha
    obtain ⟨i, hi, he⟩ := P1302.piece_read hp
    have hl' : 0 < (readMosaicPiece x P (mosaicRequests c.key.requests) m i p.request).last := by rw [← he, hl]; exact h
    refine ⟨p.request, List.mem_of_getElem? hi, ha, ?_, ?_⟩
    · intro h1; rw [h1] at hl'; exact lt_irrefl 0 hl'
    · intro t u h1; rw [h1] at hl'; exact lt_irrefl 0 hl'
  · obtain ⟨i, hi, hl⟩ := List.mem_map.1 hm
    obtain ⟨b, hb, ⟨h1, h2, rfl⟩, h4⟩ := mem_entered.1 hi
    exact child_reads hx hb h1 h2

theorem steps_stop {a : S12.Address} (h : 0 < (theCode c x P m a).steps.length) : 0 < stopStep c x P m a := by
  cases hd : mosaicCaller x a with
  | none => simp [theCode, P1596.codeAt, hd, P1596.noCode] at h
  | some d => rw [code_some hd, code_length] at h; omega

/-- An unrecorded source belongs to a disk which is kept whole, and its list is not used. -/
theorem quiet (hx : H22.Whole c P m x) {a : S12.Address} (ha : a ∈ callers c) (hf : freshAt x a = true)
    (hs : (a,0) ∉ c.key.marks) : (theCode c x P m a).steps.length = 0 ∧ H22.poolLen c x a = 0 := by
  have hb := (birth_iff hx ha).1 hf
  have hr : ¬ readsTarget c a := fun h => hs (by have := birth_mark hx.1 h; rwa [hb] at this)
  refine ⟨Nat.eq_zero_of_not_pos fun h => hr (step_reads hx (steps_stop h)), ?_⟩
  have key : ∀ n, ∀ a' ∈ callers c, a'.length = n → poolBirth x a' = a → a' = a := by
    intro n
    induction n with
    | zero =>
      intro a' ha' hl h
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      cases hf' : freshAt x [] with
      | true => exact ((birth_iff hx ha').1 hf').symm.trans h
      | false => exact absurd rfl (birth_up hx ha' hf').1
    | succ n ih =>
      intro a' ha' hl h
      cases hf' : freshAt x a' with
      | true => exact ((birth_iff hx ha').1 hf').symm.trans h
      | false =>
        obtain ⟨h1, h2, h3⟩ := birth_up hx ha' hf'
        have := ih _ (P1596.drop_mem ha' h1 h2) (by rw [List.length_dropLast]; omega) (h3.symm.trans h)
        exact (hr (this ▸ child_reads hx ha' h1 h2)).elim
  unfold H22.poolLen
  rw [List.filterMap_eq_nil_iff.2]
  · rfl
  · intro a' ha'
    refine ite_eq_right ?_
    rintro ⟨h1, h2⟩
    have := key _ a' ha' rfl h1
    subst this
    rcases h2 with h2 | h2
    · exact hr h2
    · exact h2 rfl

theorem index_lt {a : S12.Address} (h : readsTarget c a) {j : ℕ} (hj : targetPoolIndex x a = some j) :
    j < H22.poolLen c x (poolBirth x a) := by
  unfold H22.poolLen
  refine P1302.le_foldr_max (n := j + 1) (List.mem_filterMap.2 ⟨a, reads_mem h, ?_⟩)
  rw [ite_eq_left ⟨rfl, .inl h⟩, hj]; rfl

end CriticalFK.P1920
