import CriticalFK.P2070Defs

/-! P2070: mates of addresses, and `Kin` is symmetric. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2070
open I01 P866 P1995

variable {q q' : MosaicRequests} {r r' s s' : MosaicRequest} {c c' : FiniteChartCode} {a a' b b' : S12.Address}

/-! ### Requests -/

theorem sameTime_symm {t u : MosaicTime} (h : SameTime t u) : SameTime u t := by
  cases t <;> cases u <;> simp_all [SameTime]
theorem sameRequest_symm (h : SameRequest r r') : SameRequest r' r := by
  cases r <;> cases r' <;> first | exact h.elim | trivial | exact ⟨sameTime_symm h.1, sameTime_symm h.2⟩ | exact sameTime_symm h
theorem SR.chunk (h : SameRequest r r') : r'.isChunk = r.isChunk := by cases r <;> cases r' <;> first | rfl | exact h.elim
theorem SR.sweep (h : SameRequest r r') : r'.isSweep = r.isSweep := by cases r <;> cases r' <;> first | rfl | exact h.elim
theorem SR.jump (h : SameRequest r r') : r'.isJump = r.isJump := by cases r <;> cases r' <;> first | rfl | exact h.elim
theorem SR.moves (h : SameRequest r r') : moves r' = moves r := by cases r <;> cases r' <;> first | rfl | exact h.elim
theorem SR.kind (h : SameRequest r r') : requestKind r' = requestKind r := by cases r <;> cases r' <;> first | rfl | exact h.elim
theorem SR.explores (h : SameRequest r r') : explores r' = explores r := by
  cases r <;> cases r' <;> first | rfl | exact h.elim | skip
  rename_i a t a' t'
  cases t <;> cases t' <;> first | rfl | exact h.elim

theorem form_get (h : SameForm q q') {i : ℕ} (hi : q[i]? = some r) : ∃ r', q'[i]? = some r' ∧ SameRequest r r' ∧ addressBlue r'.address = addressBlue r.address ∧ r'.address.length = r.address.length := by
  have hl : i < q'.length := by rw [h.length]; exact (List.getElem?_eq_some_iff.1 hi).1
  exact ⟨_, List.getElem?_eq_getElem hl, h.form i _ _ hi (List.getElem?_eq_getElem hl)⟩

theorem form_symm (h : SameForm q q') : SameForm q' q := by
  refine ⟨h.length.symm, fun i r r' h1 h2 => ?_, fun i j r s r' s' h1 h2 h3 h4 n hn l hl => ?_⟩
  · obtain ⟨k1, k2, k3⟩ := h.form i _ _ h2 h1
    exact ⟨sameRequest_symm k1, k2.symm, k3.symm⟩
  · have e1 := (h.form i _ _ h3 h1).2.2
    have e2 := (h.form j _ _ h4 h2).2.2
    exact (h.names i j _ _ _ _ h3 h4 h1 h2 n (e1 ▸ hn) l (e2 ▸ hl)).symm

theorem form_address (h : SameForm q q') {i j : ℕ} (h1 : q[i]? = some r) (h2 : q[j]? = some s) (h3 : q'[i]? = some r') (h4 : q'[j]? = some s') :
    r'.address = s'.address ↔ r.address = s.address := by
  have := h.names i j _ _ _ _ h1 h2 h3 h4 _ le_rfl _ le_rfl
  rw [List.take_length, List.take_length] at this
  rwa [← (h.form i _ _ h1 h3).2.2, ← (h.form j _ _ h2 h4).2.2, List.take_length, List.take_length] at this

/-! ### Mates -/

theorem Mate.known (h : Mate c c' a a') : Known c a :=
  let ⟨_, _, _, _, h1, _, _, h4, _⟩ := h; ⟨_, List.mem_of_getElem? h1, h4 ▸ List.take_prefix _ _⟩

theorem mate_of (hf : SameForm (reqs c) (reqs c')) (h : Known c a) : ∃ a', Mate c c' a a' := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
  obtain ⟨r', h3, -⟩ := form_get hf hj
  exact ⟨_, j, r, r', a.length, hj, h3, h2.length_le, (List.prefix_iff_eq_take.1 h2), rfl⟩

theorem mate_symm (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') : Mate c' c a' a := by
  obtain ⟨j, s, s', n, h1, h2, h3, h4, h5⟩ := h
  exact ⟨j, s', s, n, h2, h1, (hf.form j _ _ h1 h2).2.2 ▸ h3, h5, h4⟩

/-- Mates are determined by each other. -/
theorem mate_inj (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') (h' : Mate c c' b b') : a = b ↔ a' = b' := by
  obtain ⟨j, s, s', n, h1, h2, h3, rfl, rfl⟩ := h
  obtain ⟨k, t, t', l, k1, k2, k3, rfl, rfl⟩ := h'
  exact (hf.names j k _ _ _ _ h1 k1 h2 k2 n h3 l k3).symm

theorem mate_length (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') : a'.length = a.length := by
  obtain ⟨j, s, s', n, h1, h2, h3, rfl, rfl⟩ := h
  rw [List.length_take, List.length_take, (hf.form j _ _ h1 h2).2.2]

/-- The address of a request. -/
theorem mate_address (hf : SameForm (reqs c) (reqs c')) {i : ℕ} (h1 : (reqs c)[i]? = some r) (h2 : (reqs c')[i]? = some r') : Mate c c' r.address r'.address :=
  ⟨i, r, r', r.address.length, h1, h2, le_rfl, (List.take_length).symm, by rw [← (hf.form i _ _ h1 h2).2.2, List.take_length]⟩

theorem mate_take (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') (n : ℕ) : Mate c c' (a.take n) (a'.take n) := by
  obtain ⟨j, s, s', l, h1, h2, h3, rfl, rfl⟩ := h
  exact ⟨j, s, s', min n l, h1, h2, (min_le_right _ _).trans h3, List.take_take, List.take_take⟩

/-- A prefix of a mate. -/
theorem mate_prefix (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') (hb : b <+: a) : Mate c c' b (a'.take b.length) := by
  have := mate_take hf h b.length
  rwa [← List.prefix_iff_eq_take.1 hb] at this

theorem prefix_iff (hf : SameForm (reqs c) (reqs c')) (h : Mate c c' a a') (h' : Mate c c' b b') : b <+: a ↔ b' <+: a' := by
  have key : ∀ {c c' a a' b b'}, SameForm (reqs c) (reqs c') → Mate c c' a a' → Mate c c' b b' → b <+: a → b' <+: a' := fun hf h h' hb => by
    rw [← (mate_inj hf (mate_prefix hf h hb) h').1 rfl]; exact List.take_prefix _ _
  exact ⟨key hf h h', key (form_symm hf) (mate_symm hf h) (mate_symm hf h')⟩

/-! ### Walks -/

theorem twinWalk_symm {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} (hf : SameForm (reqs c) (reqs c')) (hx : c.Realized x P m) (hx' : c'.Realized x' P' m')
    (h : TwinWalk c x P m c' x' P' m') : TwinWalk c' x' P' m' c x P m := by
  have cen : ∀ {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {i : ℕ} {r : MosaicRequest}, (reqs c)[i]? = some r → r.isChunk = true → moves r = false → firstStep c x P m i = 0 := by
    intro c x P m i r h1 h2 h3
    cases r <;> simp only [MosaicRequest.isChunk, moves, Bool.false_eq_true, reduceCtorEq] at h2 h3
    rw [P1803.firstStep_eq h1, P865.firstAt_eq h1]; rfl
  have back : ∀ {i r}, (reqs c')[i]? = some r → ∃ r0, (reqs c)[i]? = some r0 ∧ SameRequest r0 r := fun h1 =>
    let ⟨r0, k1, k2, _⟩ := form_get (form_symm hf) h1; ⟨r0, k1, sameRequest_symm k2⟩
  refine ⟨fun i i' r r' h1 h2 h3 h4 h5 => ?_, fun i i' r r' h1 h2 h3 h4 h5 h6 h7 => ?_, fun i r h1 h2 => ?_, fun i r j s s' n h1 h2 h3 h4 h5 => ?_, fun j s s' n h1 h2 h3 => ?_⟩
  · obtain ⟨r0, k1, k2⟩ := back h1
    obtain ⟨r1, l1, l2⟩ := back h2
    exact (h.order i i' r0 r1 k1 l1 (by rw [← SR.moves k2]; exact h3) (by rw [← SR.moves l2]; exact h4) ((form_address hf k1 l1 h1 h2).1 h5)).symm
  · obtain ⟨r0, k1, k2⟩ := back h1
    obtain ⟨r1, l1, l2⟩ := back h2
    have ea := (form_address hf k1 l1 h1 h2).1 h6
    have em : moves r0 = moves r1 := by rw [← SR.moves k2, ← SR.moves l2]; exact h5
    have e0 : firstStep c x P m i = firstStep c x P m i' := by
      cases hm : moves r0 with
      | true =>
        have o1 := h.order i i' r0 r1 k1 l1 hm (em ▸ hm) ea
        have o2 := h.order i' i r1 r0 l1 k1 (em ▸ hm) hm ea.symm
        omega
      | false => rw [cen k1 (by rw [← SR.chunk k2]; exact h3) hm, cen l1 (by rw [← SR.chunk l2]; exact h4) (em ▸ hm)]
    exact ⟨e0, (h.ring i i' r0 r1 k1 l1 (by rw [← SR.chunk k2]; exact h3) (by rw [← SR.chunk l2]; exact h4) em ea e0).2.symm⟩
  · obtain ⟨r0, k1, k2⟩ := back h1
    exact (h.side i r0 k1 (by rw [← SR.jump k2]; exact h2)).symm
  · obtain ⟨r0, k1, k2⟩ := back h1
    exact (h.born i r0 j s' s n k1 (by rw [← SR.jump k2]; exact h2) h4 h3 ((hf.form j _ _ h4 h3).2.2 ▸ h5)).symm
  · exact (h.fresh j s' s n h2 h1 ((hf.form j _ _ h2 h1).2.2 ▸ h3)).symm

/-- **The pair can be turned.** -/
theorem Kin.symm (K : Kin c c') : Kin c' c where
  normal := K.normal'
  normal' := K.normal
  form := form_symm K.form
  groups := K.groups.symm
  ports := K.ports.symm
  rows := K.rows.symm
  branches := K.branches.symm
  steady := K.steady'
  steady' := K.steady
  once := K.once'
  once' := K.once
  real := K.real'
  real' := K.real
  walk := fun x P m x' P' m' hx hx' => twinWalk_symm K.form hx' hx (K.walk _ _ _ _ _ _ hx' hx)

theorem Kin.ports_eq (K : Kin c c') (o : Bool) : chartPorts c'.key.requests o = chartPorts c.key.requests o := by
  unfold chartPorts; rw [K.form.length]

theorem Kin.prts (K : Kin c c') : P1801.prts c' = P1801.prts c := by unfold P1801.prts; rw [K.ports_eq, K.ports_eq]

theorem Kin.row_in (K : Kin c c') {q : Row} (h : q.In c) : q.In c' := by
  have e := K.rows
  obtain ⟨b, hb⟩ := h
  have hl : b.val < c'.rows.length := by rw [e]; exact b.isLt
  refine ⟨⟨b.val, hl⟩, ?_⟩
  have : c'.rows[b.val] = c.rows[b.val] := by simp [e]
  change _ ∈ c'.rows[b.val] ∨ _ ∈ c'.rows[b.val]
  rw [this]; exact hb

theorem Kin.fresh (K : Kin c c') {x P m x' P' m'} (hx : c.Realized x P m) (hx' : c'.Realized x' P' m') (h : Mate c c' a a') : freshAt x a = freshAt x' a' := by
  obtain ⟨j, s, s', n, h1, h2, h3, rfl, rfl⟩ := h
  exact (K.walk _ _ _ _ _ _ hx hx').fresh j s s' n h1 h2 h3

/-- The address of a port. -/
theorem Kin.adr (K : Kin c c') {t : BoundaryPort} (ht : t.1 < (reqs c).length) : Mate c c' (P1801.adr c t) (P1801.adr c' t) := by
  obtain ⟨r', h1, -⟩ := form_get K.form (List.getElem?_eq_getElem ht)
  unfold P1801.adr
  rw [h1, List.getElem?_eq_getElem ht]
  exact mate_address K.form (List.getElem?_eq_getElem ht) h1

/-! ### Slots -/
section slots
variable {x x' : PalmSample} {P P' : ℝ} {m m' : MosaicMarks} {v v' : ℕ} {s : BoundaryPort}

theorem Near2.symm {n n' : ℕ} (h : Near2 c x P m c' x' P' m' s n n') : Near2 c' x' P' m' c x P m s n' n := fun r l => (h r l).symm

theorem Kin.twin_symm (K : Kin c c') (h : Twin2 c x P m c' x' P' m' v v') : Twin2 c' x' P' m' c x P m v' v := by
  obtain ⟨s, h1, h2, a, a', h3, h4, h5⟩ := h
  exact ⟨s, by rw [K.prts]; exact h1, h2, a', a, h4, h3, h5.symm⟩
end slots

end CriticalFK.P2070
