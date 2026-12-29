import CriticalFK.P1343
import CriticalFK.P1683Step

/-! P1686: a slot of an exposed ring is new. It is on no boundary of a caller of smaller depth, on none of another caller
of the same depth, on none of its own caller up to this step, and on no original rim of such a caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1686
open I01 S03 P872 P873 P865 P1343

variable {x : PalmSample} {q : MosaicRequests}

theorem under_append {b : S12.Address} (hb : b ≠ []) (t : S12.Address) : Under b (b ++ t) := by
  induction t using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton t s ih =>
    exact ih.tail ⟨s, by unfold child; rw [ite_eq_right (by simp [hb]), List.append_assoc]⟩

/-- A caller with requests at or below it, or the blue root. -/
def Known (q : MosaicRequests) (n : S12.Address) : Prop := Occurs q n ∨ n = []

theorem Known.up {n a : S12.Address} (h : Under n a) (ha : Known q a) : Known q n := by
  rcases ha with ha | rfl
  · exact .inl (ha.up h)
  · exact .inr (List.length_eq_zero_iff.1 (Nat.le_zero.1 h.length.1))

theorem known_take {a : S12.Address} (h : Occurs q a) (j : ℕ) : Known q (a.take j) := by
  by_cases hj : a.take j = []
  · exact .inr hj
  · refine .inl (h.up ?_)
    have := under_append hj (a.drop j)
    rwa [List.take_append_drop] at this

/-- **New slots.** -/
theorem off_state (U : Unique x q) {n n' : S12.Address} (hn : Occurs q n) (hn' : Known q n') {c}
    (hc : mosaicCaller x n = some c) {l v : ℕ} (hr : RingLabel x n l v) {l' : ℕ} {z'} (hz' : mosaicState x n' l' = some z')
    (hle : n'.length < n.length ∨ n'.length = n.length ∧ (n' = n → l' ≤ l)) : v ∉ z'.disk.boundary := by
  intro hv
  obtain ⟨c', hc'⟩ := P1118.caller_of_state hz'
  by_cases hne : n' = n
  · subst hne
    obtain ⟨z, e, hz, he, hs⟩ := hr
    have hl : l' ≤ l := by rcases hle with h | h; · exact absurd h (lt_irrefl _)
                           · exact h.2 rfl
    exact hs.off (state_keep hc hl hz' hz hv hs.dart)
  have hzv : Has (St x n' l') v := by
    obtain ⟨d, -, h⟩ := P1312.mem_boundary.1 hv
    exact ⟨_, ⟨z', hz', d, rfl⟩, h⟩
  have hdis : Disjoint (nameDarts x n) (nameDarts x n') → False := fun h =>
    (hr.st.mono (st_sub hc l)).clash (hzv.mono (st_sub hc' l')) h
  have habove : Under n' n → False := by
    intro h
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hw⟩
    · exact hne h
    obtain ⟨d, hd, hsub⟩ := under_some hw hc
    obtain ⟨k, e, he, hde, hnd, ha⟩ := child_darts hd
    have h1 : Has (range e.child.dart) v := by rw [← hnd]; exact (hr.st.mono (st_sub hc l)).mono hsub
    rcases Nat.lt_or_ge k l' with hk | hk
    · exact (h1.mono ha).clash hzv (at_st hc' hk)
    · obtain ⟨u, hu, hpe, -, hsp, -⟩ := step_data hc' he
      have h2 := state_keep hc' hk hz' hu hv (h1.mono hsp.child)
      exact below_clash hw hd hc hr (by rw [hde]; exact (step_keep hpe h2).1 h1)
  rcases hn' with ho | rfl
  · rcases nest U hn ho hc hc' with h | h | h
    · have h1 := h.length
      have h2 : n'.length = n.length := by rcases hle with h | h <;> omega
      rw [← h2, List.take_length] at h1
      exact hne h1.2
    · exact habove h
    · exact hdis h
  · rcases under_root n with h | h
    · exact habove h
    · obtain ⟨pair, hp⟩ := cut_of hc
      have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
        rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
      exact hdis (hroot.symm.mono_left (under_some h hc).choose_spec.2)

/-- The original rim of a caller is the rim of a caller at or above it. -/
theorem rim_up {n : S12.Address} {c} (hc : mosaicCaller x n = some c) : ∃ n0 c0, Under n0 n ∧
    mosaicCaller x n0 = some c0 ∧ ∀ v ∈ c.originalRim, v ∈ c0.disk.boundary := by
  obtain ⟨pair, hp⟩ := cut_of hc
  have fresh : ∀ (D : EmbeddedDisk (ST1.representative x.2.1.1.1)) b, ∀ v ∈ (freshCaller x.2.1 D b).originalRim,
      v ∈ (freshCaller x.2.1 D b).disk.boundary := fun D b v h => List.mem_rotate.1 h
  have key : ∀ ρ, (∃ D b, mosaicCaller x ρ = some (freshCaller x.2.1 D b)) → Under ρ n → ∃ n0 c0, Under n0 n ∧
      mosaicCaller x n0 = some c0 ∧ ∀ v ∈ c.originalRim, v ∈ c0.disk.boundary := by
    rintro ρ ⟨D, b, h0⟩ h
    induction h generalizing c with
    | refl => cases h0.symm.trans hc; exact ⟨ρ, _, .refl, h0, fresh D b⟩
    | @tail u w hu hw ih =>
      obtain ⟨s, rfl⟩ := hw
      have hd := hc
      rw [mosaicCaller_child] at hd
      obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.mp hd
      unfold descendMosaicCaller at hd
      obtain ⟨⟨f, κ, r⟩, -, hd⟩ := Option.bind_eq_some_iff.mp hd
      dsimp only at hd
      split_ifs at hd
      obtain ⟨j, -, hd⟩ := Option.bind_eq_some_iff.mp hd
      obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp hd
      have hd' : detachedCaller x.2.1 c' e = c := Option.some.inj hd
      unfold detachedCaller at hd'
      split at hd'
      · subst hd'; exact ⟨_, _, .refl, hc, fresh _ _⟩
      · dsimp only at hd'
        split_ifs at hd' with h1
        · subst hd'; exact ⟨_, _, .refl, hc, fresh _ _⟩
        · subst hd'
          obtain ⟨n0, c0, h2, h3, h4⟩ := ih hc'
          exact ⟨n0, c0, h2.tail ⟨s, rfl⟩, h3, h4⟩
  rcases under_root n with h | h
  · exact key [] ⟨pair.1, true, by simp [mosaicCaller, hp]⟩ h
  · exact key [0] ⟨pair.2, true, by simp [mosaicCaller, hp, descendMosaicCaller]⟩ h

theorem state_valid {n : S12.Address} {c} (hc : mosaicCaller x n = some c) {l z} (hz : mosaicState x n l = some z)
    (h : 0 < l ∨ l < (mosaicTrace x n).length) : z.Valid := by
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · have hl := h.resolve_left (lt_irrefl _)
    obtain ⟨z', hz', hv, -⟩ := step_data hc (List.getElem?_eq_getElem hl)
    cases hz.symm.trans hz'
    exact hv.1
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    have hz' := hz
    rw [P874.requestState_eq hc] at hz'
    simp only [P874.stateAt, Nat.succ_eq_add_one, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at hz'
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hz'
    exact (step_data hc he).choose_spec.2.1.2.1

/-- New slots are on no rim of a birth of at most the same depth. -/
theorem off_birth (U : Unique x q) {n n' : S12.Address} (hn : Occurs q n) (hn' : Known q n') {c}
    (hc : mosaicCaller x n = some c) {l v : ℕ} (hr : RingLabel x n l v) {c'} (hc' : mosaicCaller x n' = some c')
    (hle : n'.length ≤ n.length) : v ∉ c'.disk.boundary ∧ v ∉ c'.originalRim := by
  have key : ∀ n0 c0, Known q n0 → mosaicCaller x n0 = some c0 → n0.length ≤ n.length → v ∉ c0.disk.boundary := by
    intro n0 c0 hk h0 hl
    exact off_state U hn hk hc hr (P874.requestState_zero h0)
      (hl.lt_or_eq.imp_right fun h => ⟨h, fun _ => Nat.zero_le _⟩)
  refine ⟨key n' c' hn' hc' hle, fun hv => ?_⟩
  obtain ⟨n0, c0, h1, h2, h3⟩ := rim_up hc'
  exact key n0 c0 (hn'.up h1) h2 (h1.length.1.trans hle) (h3 v hv)

end CriticalFK.P1686
