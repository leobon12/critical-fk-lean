import CriticalFK.P1598Birth

/-! P1923: the birth of a caller whose target is read is syntax of the code: it is the longest name above it which stands with a
fresh source in the marks. And its target exists, since without a target there is no step. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1923
open I01 P1302

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

/-- Below a fresh caller the list belongs to a caller between. -/
theorem list_below {b : S12.Address} (hb0 : b ≠ []) {D₀ e₀} (hb : mosaicCaller x b = some (freshCaller x.2.1 D₀ e₀)) :
    ∀ (L : ℕ) (a : S12.Address), a.length = L → a ∈ callers c → b <+: a → ∀ {d}, mosaicCaller x a = some d →
      ∃ b' ∈ callers c, b.length ≤ b'.length ∧ ∃ D e, mosaicCaller x b' = some (freshCaller x.2.1 D e) ∧ d.poolKey = D.key := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro a hL ha hab d hd
  have hfr : ∀ D e, d = freshCaller x.2.1 D e → ∃ b' ∈ callers c, b.length ≤ b'.length ∧
      ∃ D e, mosaicCaller x b' = some (freshCaller x.2.1 D e) ∧ d.poolKey = D.key := by
    rintro D e rfl
    exact ⟨a, ha, hab.length_le, D, e, hd, rfl⟩
  by_cases hne : b = a
  · subst hne
    exact hfr _ _ (Option.some.inj (hd.symm.trans hb))
  have hlt : b.length < a.length := lt_of_le_of_ne hab.length_le fun h => hne (hab.eq_of_length h)
  have hbl := List.length_pos_of_ne_nil hb0
  have h1 : a ≠ [] := by rintro rfl; simp at hlt
  have h2 : a ≠ [0] := by rintro rfl; rw [List.length_singleton] at hlt; omega
  obtain ⟨u, hu⟩ := P1596.child_of h1 h2
  obtain ⟨d', l, e, h3, -, -, h4⟩ := P1596.child_exists (n := a.dropLast) (s := u) (by rw [← hu]; exact hd)
  unfold detachedCaller at h4
  split at h4
  · exact hfr _ _ h4
  · dsimp only at h4
    split_ifs at h4
    · exact hfr _ _ h4
    · have hpre : b <+: a.dropLast := by
        refine List.prefix_of_prefix_length_le hab (List.dropLast_prefix a) ?_
        rw [List.length_dropLast]; omega
      obtain ⟨b', q1, q2, D, e', q3, q4⟩ := ih a.dropLast.length (by rw [List.length_dropLast]; omega) a.dropLast rfl
        (P1596.drop_mem ha h1 h2) hpre h3
      exact ⟨b', q1, q2, D, e', q3, by rw [h4]; exact q4⟩

/-- A caller whose target is read has a step. -/
theorem read_caller (hx : c.Realized x P m) {a : S12.Address} (h : readsTarget c a) :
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
  obtain ⟨d, hd, ht⟩ := read_caller hx h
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

/-- Every marked name above a is above the birth of a. -/
theorem birth_longest (hx : c.Realized x P m) {a b : S12.Address} (h : readsTarget c a) (hb : (b, 0) ∈ c.key.marks) (hab : b <+: a) :
    b.length ≤ (poolBirth x a).length := by
  by_cases h0 : b = []
  · subst h0; exact Nat.zero_le _
  obtain ⟨a', ha', hr', h1, -⟩ := P1598.mark_source hx hb
  obtain ⟨d', hd', -⟩ := read_caller hx hr'
  obtain ⟨-, D₀, e₀, h2, -⟩ := P1598.birth_data hx ha' hd'
  change b = _ at h1
  rw [← h1] at h2
  obtain ⟨d, hd, -⟩ := read_caller hx h
  have ha := reads_mem h
  obtain ⟨b', k1, k2, D, e, k3, k4⟩ := list_below h0 h2 _ a rfl ha hab hd
  obtain ⟨l1, D', e', l2, l3, -⟩ := P1598.birth_data hx ha hd
  have : b' = poolBirth x a := P1598.caller_unique hx k1 l1 k3 l2 (k4.symm.trans l3)
  rwa [← this]

theorem birth_same {y : PalmSample} {P' : ℝ} {m' : MosaicMarks} (hx : c.Realized x P m) (hy : c.Realized y P' m') {a : S12.Address}
    (h : readsTarget c a) : poolBirth x a = poolBirth y a := by
  have p : ∀ z : PalmSample, poolBirth z a <+: a := fun z => by rw [P1598.birth_take]; exact List.take_prefix _ _
  have h1 := birth_longest hy h (birth_mark hx h) (p x)
  have h2 := birth_longest hx h (birth_mark hy h) (p y)
  rw [P1598.birth_take x a, P1598.birth_take y a, le_antisymm h1 h2]

/-- **The birth is syntax**, and the target exists. -/
theorem birth_name (c : FiniteChartCode) : ∃ f : S12.Address → S12.Address, ∀ P m x, c.Realized x P m →
    ∀ a, readsTarget c a → f a ∈ callers c ∧ poolBirth x a = f a ∧ ∃ j, targetPoolIndex x a = some j := by
  by_cases h : ∃ P m x, c.Realized x P m
  · obtain ⟨P₀, m₀, x₀, h₀⟩ := h
    refine ⟨poolBirth x₀, fun P m x hx a ha => ?_⟩
    obtain ⟨d, hd, -⟩ := read_caller h₀ ha
    exact ⟨(P1598.birth_data h₀ (reads_mem ha) hd).1, birth_same hx h₀ ha, index_some hx ha⟩
  · exact ⟨id, fun P m x hx => (h ⟨P, m, x, hx⟩).elim⟩

end CriticalFK.P1923
