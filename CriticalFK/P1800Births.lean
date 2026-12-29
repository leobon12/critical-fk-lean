import CriticalFK.P1800Order
import CriticalFK.P1337Mark
import CriticalFK.P965Signature

/-! P1800: the jump at which a known caller is born, and its freshness, are the same in all realizations. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1800
open I01 S03 P872 P873 P865 P1629
open P866 (moves firstStep jumpEvent piece Born Known)

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks}

theorem under_prefix {a b : S12.Address} (h : a <+: b) (ha : a ≠ []) : Under a b := by
  obtain ⟨d, rfl⟩ := h
  induction d using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton d s ih =>
    refine ih.tail ⟨s, ?_⟩
    rw [child, ite_eq_right (by simp [ha]), List.append_assoc]

theorem known_cases {a : S12.Address} (h : Known c a) : a = [] ∨ Occurs (reqs c) a := by
  obtain ⟨r, hr, hp⟩ := h
  by_cases ha : a = []
  · exact .inl ha
  · exact .inr ⟨r, hr, by rintro ⟨t, u, rfl⟩; exact ha (List.prefix_nil.1 hp), under_prefix hp ha⟩

theorem jump_moves {r : MosaicRequest} (h : r.isJump = true) : moves r = true := by cases r <;> first | rfl | cases h

/-- The step of a designated jump. -/
theorem jump_event (hx : c.Realized x P m) {i r} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    ∃ z e, jumpEvent c x P m i = some e ∧ mosaicState x r.address (firstAt x P m (reqs c) i) = some z ∧
      (mosaicTrace x r.address)[firstAt x P m (reqs c) i]? = some e := by
  obtain ⟨z, e, h1, h2, -, h4⟩ := jump_before hi hr ((adm_of hx.1).valid i r hi)
  refine ⟨z, e, ?_, by rw [firstAt_eq hi]; exact h1, by rw [firstAt_eq hi]; exact h2⟩
  simp only [jumpEvent, piece, pieces_get, pieceAt]
  rw [show (mosaicRequests c.key.requests)[i]? = some r from hi]
  change ((readMosaicPiece x P (reqs c) m i r).events.head?) = _
  rw [h4]; rfl

/-! ### Keys -/

theorem key_dart {a : S12.Address} {d} {e : PeelEvent (ST1.representative x.2.1.1.1)} (hd : mosaicCaller x a = some d) (h0 : 0 < d.disk.filling.1)
    (hk : d.disk.key = e.child.key) : ∃ y ∈ nameDarts x a, y ∈ range e.child.dart := by
  by_contra h
  push Not at h
  exact P874.key_ne_of_disjoint h0 (Set.disjoint_left.2 fun y h1 h2 => h y (by rwa [nameDarts_eq hd]) h2) hk

/-- A disk which is cut off below `a` is not the disk `a`. -/
theorem not_above {a n : S12.Address} {d} {e : PeelEvent (ST1.representative x.2.1.1.1)} {l : ℕ} (hd : mosaicCaller x a = some d) (hu : Under a n) (he : (mosaicTrace x n)[l]? = some e) :
    d.disk.key ≠ e.child.key := by
  obtain ⟨cn, hcn⟩ := P1118.caller_of_trace he
  have key : Misses x a (range e.child.dart) := by
    rcases hu.cases_head with rfl | ⟨b, ⟨s, rfl⟩, hb⟩
    · exact child_misses hcn he
    · obtain ⟨d', hd', hs⟩ := under_some hb hcn
      obtain ⟨l', e', he', -, hn, -⟩ := child_darts hd'
      obtain ⟨c', h1, v, h2, h3⟩ := child_misses hd he'
      exact ⟨c', h1, v, h2, fun y hy => h3 y (hn ▸ hs (st_sub hcn l (at_sub l (child_at hcn he hy))))⟩
  obtain ⟨c', h1, v, h2, h3⟩ := key
  cases hd.symm.trans h1
  intro hk
  obtain ⟨y, hy, h4⟩ := boundary_dart ((boundary_perm hk v).1 h2)
  exact h3 y hy h4

/-- A caller with a terminal has a positive perimeter. -/
theorem live_of {q : MosaicRequests} (A : Adm x P q m) {i : ℕ} {a t} (hi : q[i]? = some (.terminal a t)) : ∃ d, mosaicCaller x a = some d ∧ 0 < d.disk.filling.1 := by
  obtain ⟨d, hd, -⟩ := A.darts hi
  refine ⟨d, hd, ?_⟩
  obtain ⟨z, hz, h0⟩ := A.alive i a t hi
  have hz' : mosaicState x a (requestStep x P q m a t) = some z := hz
  have h1 := P1374.state_length (by rw [hz']; rfl)
  have hs := P874.requestState_zero hd
  rcases Nat.eq_zero_or_pos (mosaicTrace x a).length with h2 | h2
  · rw [show requestStep x P q m a t = 0 by omega, hs] at hz'
    cases hz'; exact h0
  · have := P656.valid_perimeter (P1647.valid_state hd h2 hs)
    change d.disk.filling.1 = _ at this
    rw [this, S08.SideLengths.perimeter]; omega

/-- **Births at one realization**: only the jump at which the name is cut off gives the disk. -/
theorem born_iff (hx : c.Realized x P m) {n : S12.Address} {s i0 : ℕ} {t0} (h0 : (reqs c)[i0]? = some (.terminal (child n s) t0))
    (hn : ∃ (i1 : ℕ) (t1 : MosaicTime), (reqs c)[i1]? = some (.terminal n t1)) {l d e0} (hd : mosaicCaller x (child n s) = some d)
    (he0 : (mosaicTrace x n)[l]? = some e0) (hde : d.disk = e0.child) {i r} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    Born c x P m i (child n s) ↔ r.address = n ∧ firstAt x P m (reqs c) i = l := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨z, e1, h1, -, h3⟩ := jump_event hx hi hr
  constructor
  swap
  · rintro ⟨rfl, rfl⟩
    cases h3.symm.trans he0
    exact ⟨_, d, h1, hd, by rw [hde]⟩
  rintro ⟨e', d', h1', hd', hk⟩
  cases h1.symm.trans h1'
  cases hd.symm.trans hd'
  obtain ⟨d1, hd1, hpos⟩ := live_of A h0
  cases hd.symm.trans hd1
  obtain ⟨y, hy, hy1⟩ := key_dart hd hpos hk
  obtain ⟨i1, t1, h4⟩ := hn
  obtain ⟨cn, hcn, -⟩ := A.darts h4
  obtain ⟨cr, hcr⟩ := P1118.caller_of_trace h3
  have oa : Occurs (reqs c) (child n s) := occurs_terminal h0 .refl
  have on : Occurs (reqs c) n := occurs_terminal h4 .refl
  have hc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hr
  have or : Occurs (reqs c) r.address := occurs_moves hi hc
  have yl : y ∈ At x n l := child_at hcn he0 (by rwa [nameDarts_eq hd, hde] at hy)
  have yr : y ∈ At x r.address (firstAt x P m (reqs c) i) := child_at hcr h3 hy1
  have yr' := st_sub hcr _ (at_sub _ yr)
  have same : ∀ {b l l'}, (∃ cb, mosaicCaller x b = some cb) → y ∈ At x b l → y ∈ At x b l' → l = l' := fun ⟨cb, hb⟩ h1 h2 => by
    by_contra hne
    exact Set.disjoint_left.1 (at_disj hb hne) h1 h2
  rcases nest A.unique on or hcn hcr with hu | hu | hu
  · rcases hu.cases_head with e | ⟨b, ⟨s', rfl⟩, hb⟩
    · subst e
      exact ⟨rfl, same ⟨_, hcr⟩ yr yl⟩
    · exfalso
      obtain ⟨d2, hd2, hs2⟩ := under_some hb hcr
      by_cases hss : s = s'
      · subst hss; exact not_above hd hb h3 hk
      · exact Set.disjoint_left.1 (child_apart A.unique hss oa (Occurs.up hb or) hd hd2) hy (hs2 yr')
  · rcases hu.cases_head with e | ⟨b, ⟨s', rfl⟩, hb⟩
    · obtain rfl := e
      exact ⟨rfl, same ⟨_, hcr⟩ yr yl⟩
    · exfalso
      obtain ⟨d2, hd2, hs2⟩ := under_some hb hcn
      obtain ⟨l', e', he', hde', hn', ha'⟩ := child_darts hd2
      have := same ⟨_, hcr⟩ yr (ha' (hn' ▸ hs2 (st_sub hcn _ (at_sub _ yl))))
      subst this
      cases h3.symm.trans he'
      have h5 := A.unique _ _ (Occurs.up hb on) oa _ _ hd2 hd (by rw [hde', hk])
      have h6 := (Under.length hb).1
      rw [h5, child_length] at h6
      omega
  · exact absurd yr' (Set.disjoint_left.1 hu (st_sub hcn _ (at_sub _ yl)))

/-- A root is not cut off by a jump. -/
theorem root_born (hx : c.Realized x P m) {a : S12.Address} (ha : a = [] ∨ a = [0]) (hl : ∃ d, mosaicCaller x a = some d ∧ 0 < d.disk.filling.1)
    {i r} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) : ¬ Born c x P m i a := by
  rintro ⟨e, d, h1, hd, hk⟩
  obtain ⟨z, e1, h1', -, h3⟩ := jump_event hx hi hr
  cases h1.symm.trans h1'
  obtain ⟨d', hd', hpos⟩ := hl
  cases hd.symm.trans hd'
  obtain ⟨cr, hcr⟩ := P1118.caller_of_trace h3
  obtain ⟨y, hy, hy1⟩ := key_dart hd hpos hk
  have yr := st_sub hcr _ (at_sub _ (child_at hcr h3 hy1))
  obtain ⟨pair, hp⟩ := cut_of hd
  have hroot : Disjoint (nameDarts x []) (nameDarts x [0]) := by
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  rcases under_root r.address with h | h <;> rcases ha with rfl | rfl
  · exact not_above hd h h3 hk
  · exact Set.disjoint_left.1 hroot ((under_some h hcr).choose_spec.2 yr) hy
  · exact Set.disjoint_left.1 hroot hy ((under_some h hcr).choose_spec.2 yr)
  · exact not_above hd h h3 hk

/-- The blue root has a positive perimeter, because the central ring is cut. -/
theorem blue_live (hN : NormalQ (reqs c)) (hx : c.Realized x P m) : ∃ d, mosaicCaller x [] = some d ∧ 0 < d.disk.filling.1 := by
  obtain ⟨C, hC, -⟩ := hN.central
  have hne : C ≠ [] := by rintro rfl; cases hC
  obtain ⟨i, -, u, hi⟩ := slices_first hC hne
  have hv := (adm_of hx.1).valid i _ hi
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hv.2.1
  obtain ⟨d, hd⟩ := P1117.caller_of_state (show mosaicState x [] 0 = some z from hz)
  obtain ⟨pair, hp⟩ := cut_of hd
  refine ⟨d, hd, ?_⟩
  have h1 : d = freshCaller x.2.1 pair.1 true := by simpa [mosaicCaller, hp] using hd.symm
  rw [h1]
  change 0 < pair.1.filling.1
  rw [(P874.central_split x hp).2.1]
  have h2 := hv.2.2.2
  rw [request_eq] at h2
  have := h2.2.2.2.2.2.2; omega

/-- One request for all realizations at which a named child is born. -/
theorem birth_place (H : Normal c) {n : S12.Address} {s i0 : ℕ} {t0} (h0 : (reqs c)[i0]? = some (.terminal (child n s) t0)) (hex : ∃ x P m, c.Realized x P m) :
    ∃ (j : ℕ) (r : MosaicRequest), (reqs c)[j]? = some r ∧ r.isJump = true ∧ r.address = n ∧ ∀ x P m, c.Realized x P m → ∃ d e,
      mosaicCaller x (child n s) = some d ∧ (mosaicTrace x n)[firstAt x P m (reqs c) j]? = some e ∧ d.disk = e.child := by
  have term : ∃ (i1 : ℕ) (t1 : MosaicTime), (reqs c)[i1]? = some (.terminal n t1) := by
    obtain ⟨_, _, i, t, h, -⟩ := H.chains n (occurs_terminal h0 (.single ⟨s, rfl⟩))
    exact ⟨i, t, h⟩
  obtain ⟨S, hS⟩ := births_of H.chains H.names H.links i0 _ t0 h0
  -- a request at the step of the birth works on `n`
  have own : ∀ x P m, c.Realized x P m → ∀ {j r n' e d}, (reqs c)[j]? = some r → r.isJump = true → r.address = n' → mosaicCaller x (child n s) = some d →
      (mosaicTrace x n')[firstAt x P m (reqs c) j]? = some e → d.disk = e.child → n' = n := by
    intro x P m hx j r n' e d hj hr ha hd he hde
    subst ha
    obtain ⟨_, e1, h1, -, h3⟩ := jump_event hx hj hr
    cases he.symm.trans h3
    obtain ⟨l, e0, h4, h5, -⟩ := child_darts hd
    exact ((born_iff hx h0 term hd h4 h5 hj hr).1 ⟨e, d, h1, hd, by rw [hde]⟩).1
  cases S with
  | blue => obtain ⟨x, P, m, hx⟩ := hex; have := congrArg List.length (hS x P m hx); rw [child_length] at this; cases this
  | red =>
    obtain ⟨x, P, m, hx⟩ := hex
    have h1 : child n s = [0] := hS x P m hx
    unfold child at h1
    split_ifs at h1 with h2
    · simp at h1
    · exact absurd (List.append_eq_singleton_iff.1 h1) (by simp [h2])
  | bridge j =>
    obtain ⟨x, P, m, hx⟩ := hex
    obtain ⟨d, n', ε, p, e, h1, h2, h3, -, h5, h6⟩ := hS x P m hx
    have fs : ∀ {x P m} {p : MosaicPiece x}, pieceAt x P m (reqs c) j = some p → p.first = firstAt x P m (reqs c) j := fun h => by simp [firstAt, h]
    rw [fs h3] at h5
    obtain rfl := own x P m hx h2 rfl rfl h1 h5 h6
    refine ⟨j, _, h2, rfl, rfl, fun x P m hx => ?_⟩
    obtain ⟨d, n'', ε', p, e, h1, h2', h3, -, h5, h6⟩ := hS x P m hx
    cases h2.symm.trans h2'
    rw [fs h3] at h5
    exact ⟨d, e, h1, h5, h6⟩
  | ring C =>
    have key : ∀ x P m, c.Realized x P m → ∃ d e, mosaicCaller x (child n s) = some d ∧ d.disk = e.child ∧ C.Nonempty ∧
        ∀ j ∈ C, j ∈ rings (reqs c) n ∧ (mosaicTrace x n)[firstAt x P m (reqs c) j]? = some e := by
      intro x P m hx
      have A : Adm x P (reqs c) m := adm_of hx.1
      obtain ⟨d, n', l, e, side, runs, h1, h2, h3, h4, ⟨i, hi, rfl⟩, h6, h7⟩ := hS x P m hx
      obtain ⟨r, k1, k2, k3⟩ := mem_rings.1 hi
      obtain rfl := own x P m hx k1 (ring_jump k2).1 k3 h1 h2 h4
      refine ⟨d, e, h1, h4, ?_, fun j hj => ?_⟩
      · by_contra hC
        rw [Finset.not_nonempty_iff_eq_empty] at hC
        subst hC
        have h8 := (ring_lengths A hi h2 h3).2
        rw [Finset.sum_eq_zero fun i hi => h7 i hi (Finset.notMem_empty i)] at h8
        obtain ⟨cn, hcn⟩ := P1118.caller_of_trace h2
        obtain ⟨_, -, hpe, -⟩ := step_data hcn h2
        have h9 := (P1172.event_face hpe h3).2.1
        obtain ⟨d', hd', h10⟩ := live_of A h0
        cases h1.symm.trans hd'
        rw [h4] at h10
        omega
      · obtain ⟨g1, g2⟩ := Finset.mem_filter.1 (h6 hj)
        exact ⟨g1, by rw [g2]; exact h2⟩
    obtain ⟨x, P, m, hx⟩ := hex
    obtain ⟨_, _, -, -, ⟨j, hj⟩, h1⟩ := key x P m hx
    obtain ⟨r, k1, k2, k3⟩ := mem_rings.1 (h1 j hj).1
    refine ⟨j, r, k1, (ring_jump k2).1, k3, fun x P m hx => ?_⟩
    obtain ⟨d, e, g1, g2, -, g3⟩ := key x P m hx
    exact ⟨d, e, g1, (g3 j hj).2, g2⟩

/-- **Mothers.** -/
theorem born_of (H : Normal c) {x' P' m'} (hx : c.Realized x P m) (hx' : c.Realized x' P' m') {i r a} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true)
    (ha : Known c a) : Born c x P m i a ↔ Born c x' P' m' i a := by
  have term : ∀ {a}, Occurs (reqs c) a → ∃ (i1 : ℕ) (t1 : MosaicTime), (reqs c)[i1]? = some (.terminal a t1) := fun ha => by
    obtain ⟨_, _, i, t, h, -⟩ := H.chains _ ha
    exact ⟨i, t, h⟩
  have root : (a = [] ∨ a = [0]) → ∀ {x P m}, c.Realized x P m → ¬ Born c x P m i a := by
    intro h0 x P m hx
    refine root_born hx h0 ?_ hi hr
    rcases known_cases ha with rfl | h1
    · exact blue_live H.form hx
    · obtain ⟨i1, t1, h2⟩ := term h1
      exact live_of (adm_of hx.1) h2
  rcases child_cases a with h | h | ⟨n, s, rfl⟩
  · exact iff_of_false (root (.inl h) hx) (root (.inl h) hx')
  · exact iff_of_false (root (.inr h) hx) (root (.inr h) hx')
  have oa := (known_cases ha).resolve_left fun h => by have := congrArg List.length h; rw [child_length] at this; cases this
  obtain ⟨i0, t0, h0⟩ := term oa
  have hn := term (Occurs.up (.single ⟨s, rfl⟩) oa)
  obtain ⟨j, rj, h1, h2, h3, h4⟩ := birth_place H h0 ⟨x, P, m, hx⟩
  obtain ⟨d, e, g1, g2, g3⟩ := h4 x P m hx
  obtain ⟨d', e', g1', g2', g3'⟩ := h4 x' P' m' hx'
  rw [born_iff hx h0 hn g1 g2 g3 hi hr, born_iff hx' h0 hn g1' g2' g3' hi hr]
  refine and_congr_right fun hrn => ?_
  have o1 := order_of H.form hx hx' hi h1 (jump_moves hr) (jump_moves h2) (hrn.trans h3.symm)
  have o2 := order_of H.form hx hx' h1 hi (jump_moves h2) (jump_moves hr) (h3.trans hrn.symm)
  constructor <;> intro h <;> omega

/-! ### Freshness -/

theorem birth_fresh {n : S12.Address} (hA : P1337.Apart x n) {d} (hd : mosaicCaller x n = some d) : P866.freshAt x (poolBirth x n) = some true := by
  obtain ⟨J, b, h1, -⟩ := P964.last_fresh n hd
  rw [P866.freshAt, P964.poolBirth_eq hd hA h1]; exact h1.fresh

/-- A caller which is explored: its freshness is recorded in the key. -/
theorem fresh_marks (hx : c.Realized x P m) {i : ℕ} {a t} (hi : (reqs c)[i]? = some (.terminal a t)) (ht : t ≠ .start) :
    P866.freshAt x a = some true ↔ (a, 0) ∈ c.key.marks := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨d, hd, -⟩ := A.darts hi
  have e' : c.key.marks = chartMarkKeys x c.key.requests := congrArg (fun k => k.key.marks) hx.2.symm
  constructor
  · intro h
    have h1 : d.fresh = true := by simpa [P866.freshAt, hd] using h
    obtain ⟨-, -, -, -, h2⟩ := P1337.birth_of (P1337.apart_of hx.1 (List.mem_of_getElem? hi)) hd
    rw [e']
    refine List.mem_dedup.2 (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? hi, ?_⟩)
    have h3 : (a, 0) ∈ callerMarkKeys x a := by
      have := h2.1 h1
      simp only [MosaicRequest.address] at this
      unfold callerMarkKeys; rw [this]; exact List.mem_cons_self
    cases t <;> first | exact absurd rfl ht | exact h3
  · intro h
    rw [e'] at h
    obtain ⟨r, hr, hk⟩ := List.mem_flatMap.1 (List.mem_dedup.1 h)
    have hc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hk
    have hk : (a, 0) ∈ callerMarkKeys x r.address := by
      split at hk
      · cases hk
      · cases hk
      · exact hk
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hr
    obtain ⟨d', hd'⟩ := caller_of (A.valid j r hj) hc
    have h1 : a = poolBirth x r.address := by
      unfold callerMarkKeys at hk
      rcases List.mem_cons.1 hk with h | h
      · exact congrArg Prod.fst h
      · obtain ⟨j, -, h⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 h)
        cases h
    rw [h1]
    exact birth_fresh (P1337.apart_of hx.1 hr) hd'

/-- A caller which is retained at birth: its second port is empty exactly if it is fresh. -/
theorem fresh_port (hx : c.Realized x P m) {i : ℕ} {a} (hi : (reqs c)[i]? = some (.terminal a .start)) :
    P866.freshAt x a = some true ↔ chartInterface x P c.key.requests m (i, false, 1) = [] := by
  have A : Adm x P (reqs c) m := adm_of hx.1
  obtain ⟨d, hd, -⟩ := A.darts hi
  obtain ⟨z, hz, h0⟩ := A.alive i a .start hi
  have hp : chartInterface x P c.key.requests m (i, false, 1) =
      ((readMosaicPiece x P (reqs c) m i (.terminal a .start)).inputs[1]?).getD [] := by
    simp only [chartInterface, pieces_get, pieceAt]
    rw [show (mosaicRequests c.key.requests)[i]? = some _ from hi]; rfl
  rw [hp]
  have hl : (readMosaicPiece x P (reqs c) m i (.terminal a .start)).last = 0 := rfl
  have h1 : P866.freshAt x a = some d.fresh := by rw [P866.freshAt, hd]; rfl
  have h2 : ((mosaicCaller x (MosaicRequest.terminal a .start).address).map (·.fresh)).getD false = d.fresh := by
    rw [show mosaicCaller x (MosaicRequest.terminal a .start).address = some d from hd]; rfl
  unfold MosaicPiece.inputs
  simp only [request_eq, hz]
  rw [h1, h2, hl]
  cases d.fresh
  · rw [ite_eq_right (by simp)]
    exact iff_of_false (by simp) (by unfold sideLabels; exact List.cons_ne_nil _ _)
  · rw [ite_eq_left ⟨rfl, rfl⟩]; exact iff_of_true rfl rfl

end CriticalFK.P1800
