import CriticalFK.P2119Whole

/-! P1920: a caller of a whole chart which makes a step, or has a child in the chart, has a recorded target; and a birth with a
recorded target has a recorded source. So the only numbers which a chart uses without recording them are later entries of
target lists. (`read_caller`, `index_some` follow P1923Birth.) -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2119
open I01 S03 P656 P659 P873 P872
open P1302 (callers entered readsTarget stopStep childStep targetIndex)
open P1596 (theCode code_some code_length mem_entered)

open P1920 (slotsOf freshAt read_steps index_some reads_mem birth_mark steps_stop)
variable {N : ℕ} {c : FiniteChartCode} {P : ℝ} {m : MosaicMarks} {x : PalmSample}

/-- A disk with a child in the chart is not kept whole. -/
theorem kept_childless (hx : Good c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0])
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

theorem child_reads (hx : Good c P m x) {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    readsTarget c b.dropLast := by
  obtain ⟨t, ht⟩ := hx.2.2.1.1 _ (P1596.drop_mem hb h1 h2)
  refine ⟨_, ht, rfl, ?_, fun _ _ h => by cases h⟩
  intro h
  rw [h] at ht
  exact kept_childless hx hb h1 h2 ht

/-- A caller with a seen step has a recorded target. -/
theorem step_reads (hx : Good c P m x) {a : S12.Address} (h : 0 < stopStep c x P m a) : readsTarget c a := by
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

/-- An unrecorded source belongs to a disk which is kept whole, and its list is not used. -/
theorem quiet (hx : Good c P m x) {a : S12.Address} (ha : a ∈ callers c) (hf : freshAt x a = true)
    (hs : (a,0) ∉ c.key.marks) : (theCode c x P m a).steps.length = 0 ∧ seen c N x a = 0 := by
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
  rw [seen, ite_eq_right hs, max_eq_left (Nat.zero_le _)]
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
    j < seen c N x (poolBirth x a) := by
  refine lt_of_lt_of_le ?_ poolLen_le_seen
  unfold H22.poolLen
  refine P1302.le_foldr_max (n := j + 1) (List.mem_filterMap.2 ⟨a, reads_mem h, ?_⟩)
  rw [ite_eq_left ⟨rfl, .inl h⟩, hj]; rfl

end CriticalFK.P2119
