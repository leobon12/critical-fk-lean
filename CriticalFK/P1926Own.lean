import CriticalFK.P1755Gap

/-! P1926: the owner of a triangle of ANY step of a caller which the chart uses, also behind the last seen step
(`P1597.step_owner` treats the steps in front of it). So a caller without a terminal has no triangle behind its last seen
step, and the disk of a designated jump which is not entered has no triangle. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1926
open I01 S03 P873 P872 P865 P1302 P1597

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- `P865.nest` for a caller which the chart uses, also for the blue root under a central request alone. -/
theorem nest_caller (A : Adm x P (mosaicRequests c.key.requests) m) {a : S12.Address} (ha : a ∈ callers c) {r : MosaicRequest}
    (hr : r ∈ mosaicRequests c.key.requests) (hc : ¬ IsCentral r) {ca cr} (hca : mosaicCaller x a = some ca)
    (hcr : mosaicCaller x r.address = some cr) :
    Under a r.address ∨ Under r.address a ∨ Disjoint (nameDarts x a) (nameDarts x r.address) := by
  by_cases ho : Occurs (mosaicRequests c.key.requests) a
  · exact nest A.unique ho ⟨r, hr, hc, .refl⟩ hca hcr
  obtain ⟨r0, h0, hu⟩ := mem_callers.1 ha
  have hc0 : IsCentral r0 := by by_contra h; exact ho ⟨r0, h0, h, hu⟩
  obtain ⟨t, u, rfl⟩ := hc0
  obtain rfl : a = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hu.length.1)
  rcases under_root r.address with h | h
  · exact .inl h
  · obtain ⟨pair, hp⟩ := cut_of hca
    refine .inr (.inr (Disjoint.mono_right (under_some h hcr).choose_spec.2 ?_))
    rw [(root_darts hp).1, (root_darts hp).2]
    exact (P874.central_split x hp).1

/-- **The owner of a triangle.** -/
theorem owner (A : Adm x P (mosaicRequests c.key.requests) m) (hL : Lively x P (mosaicRequests c.key.requests) m)
    {a : S12.Address} {l : ℕ} (ha : a ∈ callers c) {t}
    (ht : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ At x a l) :
    l ∈ entered c x a ∨ ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.address = a ∧
      ((r.isSweep = true ∧ (rd c x P m i r).first ≤ l ∧ l < (rd c x P m i r).last) ∨
        ((∃ u, r = .terminal a u) ∧ (rd c x P m i r).first ≤ l) ∨
        (r.isJump = true ∧ (rd c x P m i r).first = l ∧ ∃ e, (mosaicTrace x a)[l]? = some e ∧
          (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉ range e.child.dart)) := by
  obtain ⟨ca, hca⟩ : ∃ ca, mosaicCaller x a = some ca := by
    obtain ⟨z, e, hz, -⟩ := ht
    cases h : mosaicCaller x a with
    | none => simp [mosaicState, h] at hz
    | some ca => exact ⟨ca, rfl⟩
  have hself : ∀ {n : S12.Address} {l l' : ℕ} {d ca} (_ : mosaicCaller x n = some ca),
      d ∈ At x n l → d ∈ At x n l' → l = l' := by
    intro n l l' d ca hn h1 h2
    by_contra h
    exact disjoint_left.mp (at_disj hn h) h1 h2
  have hna := st_sub hca _ (at_sub _ ht)
  obtain ⟨i, r, hi, hcell⟩ := A.cover (centreOf x t)
  have hv := A.valid i r hi
  by_cases hr : IsCentral r
  · exfalso
    obtain ⟨u, v, rfl⟩ := hr
    obtain ⟨pair, hp⟩ := cut_of hca
    exact (P874.central_split x hp).2.2.2 _ _ t hcell (in_roots hp hca hna)
  obtain ⟨cr, hcr⟩ := caller_of hv hr
  have hcase := centre_cases hv hr hcell
  have hin : (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∈ nameDarts x r.address := by
    rcases hcase with ⟨-, l', -, -, h⟩ | ⟨-, h⟩ | ⟨-, e1, -, h, -⟩
    · exact st_sub hcr _ (at_sub _ h)
    · exact st_sub hcr _ h
    · exact st_sub hcr _ (at_sub _ h)
  have hrm : r ∈ mosaicRequests c.key.requests := List.mem_of_getElem? hi
  by_cases heq : a = r.address
  · subst heq
    refine .inr ⟨i, r, hi, rfl, ?_⟩
    rcases hcase with ⟨⟨u, v, hk⟩, l', h1, h2, h3⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨hj, e1, h1, h2, h3⟩
    · obtain rfl := hself hca ht h3
      exact .inl ⟨by rw [hk]; rfl, h1, h2⟩
    · refine .inr (.inl ⟨⟨u, hk⟩, ?_⟩)
      by_contra h
      exact disjoint_left.mp (at_st hca (not_le.1 h)) ht h3
    · have hf := hself hca ht h2
      exact .inr (.inr ⟨hj, hf.symm, e1, by rw [hf]; exact h1, h3⟩)
  rcases nest_caller A ha hrm hr hca hcr with h | h | h
  · rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h' heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hcr
      obtain ⟨l', e', hl', he', hn⟩ := mem_entered hrm hw hd
      have h1 := hsub hin
      rw [hn] at h1
      obtain rfl := hself hca ht (child_at hca he' h1)
      exact .inl hl'
  · exfalso
    rcases Relation.ReflTransGen.cases_head h with h' | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact absurd h'.symm heq
    · obtain ⟨d, hd, hsub⟩ := under_some hw hca
      obtain ⟨r1, hr1, hu1⟩ := mem_callers.1 ha
      obtain ⟨l', e', hl', he', hn⟩ := mem_entered hr1 (hw.trans hu1) hd
      have h1 := hsub hna
      rw [hn] at h1
      have h2 := child_at hcr he' h1
      rcases hcase with ⟨⟨u, v, hk⟩, l2, h3, h4, h5⟩ | ⟨⟨u, hk⟩, h3⟩ | ⟨-, e1, h3, h4, h5⟩
      · obtain rfl := hself hcr h5 h2
        rw [hk] at h3 h4
        exact absurd (sweep_free A hL rfl hl' (hi.trans (congrArg some hk)) h3) (not_le.mpr h4)
      · have hs := terminal_free A hL rfl hl' (hi.trans (congrArg some hk))
        rw [← hk] at hs
        exact disjoint_left.mp (at_st hcr hs) h2 h3
      · obtain rfl := hself hcr h4 h2
        obtain rfl := Option.some.inj (h3.symm.trans he')
        exact h5 h1
  · exact (disjoint_left.mp h hna hin).elim

/-- A step which cuts off a triangle is entered, or in a sweep, or behind a terminal. -/
theorem owner_child (A : Adm x P (mosaicRequests c.key.requests) m) (hL : Lively x P (mosaicRequests c.key.requests) m)
    {a : S12.Address} {l : ℕ} (ha : a ∈ callers c) {e} (he : (mosaicTrace x a)[l]? = some e) (hvol : diskVolume e.child.filling.2 ≠ 0) :
    l ∈ entered c x a ∨ ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ r.address = a ∧
      ((r.isSweep = true ∧ (rd c x P m i r).first ≤ l ∧ l < (rd c x P m i r).last) ∨
        ((∃ u, r = .terminal a u) ∧ (rd c x P m i r).first ≤ l)) := by
  obtain ⟨ca, hca⟩ : ∃ ca, mosaicCaller x a = some ca := by
    cases h : mosaicCaller x a with
    | none => simp [mosaicTrace, h] at he
    | some ca => exact ⟨ca, rfl⟩
  obtain ⟨z, hz, hpe, hx, -, -⟩ := step_data hca he
  obtain ⟨t, ht⟩ := volume_flag (exact_event hx hpe).1 hvol
  rcases owner A hL ha (child_at hca he ht) with h | ⟨i, r, hi, hr, h | h | ⟨-, -, e', h1, h2⟩⟩
  · exact .inl h
  · exact .inr ⟨i, r, hi, hr, .inl h⟩
  · exact .inr ⟨i, r, hi, hr, .inr h⟩
  · obtain rfl := Option.some.inj (h1.symm.trans he)
    exact absurd ht h2

/-- **The disk of a designated jump** with a triangle is entered. -/
theorem jump_entered (A : Adm x P (mosaicRequests c.key.requests) m) (hL : Lively x P (mosaicRequests c.key.requests) m)
    {k : ℕ} {r : MosaicRequest} (hk : (mosaicRequests c.key.requests)[k]? = some r) (hj : r.isJump = true) {e}
    (he : (mosaicTrace x r.address)[(rd c x P m k r).first]? = some e) (hvol : diskVolume e.child.filling.2 ≠ 0) :
    (rd c x P m k r).first ∈ entered c x r.address := by
  have ha : r.address ∈ callers c := mem_callers.2 ⟨r, List.mem_of_getElem? hk, .refl⟩
  have hl := (P1755.jump_first hk hj (A.valid k r hk)).2
  rcases owner_child A hL ha he hvol with h | ⟨i, r', hi, hr, h⟩
  · exact h
  exfalso
  have hik : i ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (hi.symm.trans hk)
    rcases h with ⟨h, -⟩ | ⟨⟨u, h⟩, -⟩
    · cases r' <;> simp_all [MosaicRequest.isJump, MosaicRequest.isSweep]
    · rw [h] at hj; cases hj
  have hs := A.separate i r' k r hi hk hik
  unfold MosaicPiece.Separate at hs
  rw [request_eq, request_eq] at hs
  unfold rd at h hl
  rcases h with ⟨h, h1, h2⟩ | ⟨⟨u, h⟩, h1⟩
  · cases r' <;> simp only [MosaicRequest.isSweep, Bool.false_eq_true] at h
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
    all_goals
      rcases hs hr with h3 | h3 | h3
      · omega
      · omega
      · exact absurd h3.1 (by simp [MosaicRequest.isJump])
  · subst h
    cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
    all_goals
      have := hs rfl
      omega

end CriticalFK.P1926
#print axioms CriticalFK.P1926.owner
#print axioms CriticalFK.P1926.jump_entered
