import CriticalFK.P2132Plan
import CriticalFK.P2129Open
import CriticalFK.P1647Chain

/-! P2227: `P2132.Gap4` (the two sides of one ring never feed one piece). A ring is a whole loop (`stay`), so two slices with places on one loop are slices of the ring of one step of one
caller (`step_unique`), or both are slices of the central ring. All labels which a piece consumes are on the boundary of ONE state of its caller (`eats`). A label on the outer side is
the number of a dart of the disk after the step, a label on the inner side of a dart of the child, and it is not on the boundary before the step; no state of any caller has both on its
boundary (`two_sides`). For the central ring the two labels are darts of the two roots (`roots_apart`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2227
open I01 S03 P1856 P2051 P872 P873 P2129
open P865 (Under Occurs Unique isRing request_eq)

section ring
variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M} {φ : Fin r.length → Bool → ST1.Flag n}

theorem step_cases {t u : ST1.Flag n} (h : (ST1.interfaceGraph M.1.val M.2).Adj t u) : u = ST1.across M.1.val 1 t ∨ u = seam M t := by
  rcases h.2 with (h | h) | (h | h)
  · exact .inl h.symm
  · exact .inr h.symm
  · exact .inl (by rw [← h, P70.across_involutive])
  · exact .inr (by rw [show t = seam M u from h.symm, P70.seam_involutive])

/-- The loop of a flag of a ring stays in the ring. -/
theorem stay (R : Ringed r φ) {t u : ST1.Flag n} (h : (ST1.interfaceGraph M.1.val M.2).Reachable t u) : (∃ i b, t = φ i b) → ∃ i b, u = φ i b := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact id
  | cons h w ih =>
    rintro ⟨i, b, rfl⟩
    refine ih ?_
    rcases step_cases h with rfl | rfl
    · cases b
      · exact ⟨_, _, R.prev i⟩
      · exact ⟨_, _, R.next i⟩
    · exact ⟨i, !b, (R.half i b).symm⟩
end ring

section callers
variable {x : PalmSample} {q : MosaicRequests} {n a : S12.Address} {l : ℕ}

/-- The flags of the ring of a step are taken off by the step and do not lie in the child. -/
theorem ring_off {z : PeelState (mp x)} {e : Ev x} (hz : mosaicState x n l = some z) (he : (mosaicTrace x n)[l]? = some e) {s runs} (hs : e.step = .face s runs)
    {φ} (R : Ringed (facePanel x.2.1 z e) φ) (i b) : .inl (φ i b) ∈ P872.At x n l ∧ .inl (φ i b) ∉ range e.child.dart := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨b', hb'⟩ := R.flag i
  have ht : triangleOf (mp x) (φ i b) = triangleOf (mp x) (φ i b') := by
    rcases Bool.eq_or_eq_not b b' with rfl | rfl
    · rfl
    · rw [R.half]; exact P70.triangleOf_seam _ _
  refine exposed_at hc he hz ?_
  unfold exposedOperation; rw [hs]
  exact .inl (P1312.slice_flag (Nat.zero_le _) (panel_bound hs i) hb' ht ⟨P874.centre, rfl⟩)

/-- A dart which the step l takes off and which belongs to a caller below a child lies in the child of this step. -/
theorem in_child {e : Ev x} (he : (mosaicTrace x n)[l]? = some e) {s : ℕ} (hu : Under (child n s) a) {c} (hc : mosaicCaller x a = some c)
    {d} (hd : d ∈ P872.At x n l) (ha : d ∈ nameDarts x a) : nameDarts x a ⊆ range e.child.dart := by
  obtain ⟨e', c', hc', he', h1, h2⟩ := P1514.below_birth hu hc
  have hl : l = P1514.birthStep x n s := by
    by_contra h; exact disjoint_left.1 (at_disj hc' h) hd (h2 (h1 ha))
  rw [← hl] at he'
  cases he.symm.trans he'
  exact h1

/-- **The step of a ring is unique.** -/
theorem step_unique (U : Unique x q) (hn : Occurs q n) (ha : Occurs q a) {l' : ℕ} {e e' : Ev x} (he : (mosaicTrace x n)[l]? = some e) (he' : (mosaicTrace x a)[l']? = some e')
    {d} (h1 : d ∈ P872.At x n l) (h2 : d ∉ range e.child.dart) (h1' : d ∈ P872.At x a l') (h2' : d ∉ range e'.child.dart) : n = a ∧ l = l' := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨c', hc'⟩ := P1118.caller_of_trace he'
  have g := st_sub hc _ (at_sub _ h1)
  have g' := st_sub hc' _ (at_sub _ h1')
  have key : n = a := by
    rcases P865.nest U hn ha hc hc' with k | k | k
    · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨_, ⟨s, rfl⟩, hu⟩
      · rfl
      · exact absurd (in_child he hu hc' h1 g' g') h2
    · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨_, ⟨s, rfl⟩, hu⟩
      · rfl
      · exact absurd (in_child he' hu hc h1' g g) h2'
    · exact absurd g' (disjoint_left.1 k g)
  subst key
  refine ⟨rfl, ?_⟩
  by_contra h; exact disjoint_left.1 (at_disj hc h) h1 h1'

/-- A slot of an earlier state, or of a state of a caller above, which is still a dart, is on the boundary (compare `P1647.none_above`). -/
theorem old_slot {r : ℕ} {y z : PeelState (mp x)} (hy : mosaicState x a r = some y) (hz : mosaicState x n l = some z) (hA : 0 < (mosaicTrace x a).length)
    (h : (a = n ∧ r ≤ l) ∨ ∃ s, Under (child a s) n) {d} (hd : d ∈ range z.disk.dart) (h2 : sideNumber d ∈ y.disk.boundary) : sideNumber d ∈ z.disk.boundary := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨c', hc'⟩ := P1118.caller_of_state hy
  have inj : P799.OldBoundary y.disk.boundary y.disk := P799.oldBoundary_of_subset (P1647.valid_state hc' hA hy).1 fun t ht => ht
  rcases h with ⟨rfl, h3⟩ | ⟨s, hu⟩
  · exact P1647.old_mem (P1647.old_state hc h3 hy hz inj) h2 ⟨d, hd, rfl⟩
  · obtain ⟨e, c'', hc'', he, k1, k2⟩ := P1514.below_birth hu hc
    have hdn := k1 (st_sub hc _ ⟨z, hz, hd⟩)
    rcases lt_or_ge (P1514.birthStep x a s) r with h3 | h3
    · obtain ⟨d', hd', hdv'⟩ := P1647.slot_of h2
      obtain rfl := P656.sideNumber_injective hdv'
      exact (disjoint_left.mp (at_st hc' h3) (k2 hdn) ⟨y, hy, hd'⟩).elim
    · obtain ⟨d0, hd0, -⟩ := P865.under_some hu hc
      obtain ⟨c1, e1, h4, h5, rfl⟩ := P1647.birth_full hd0
      obtain ⟨z1, hz1, hpe, -⟩ := step_data h4 h5
      obtain ⟨f, hf, hfe⟩ := (P659.event_sub hpe).1
      have h6 := P799.oldBoundary_sub (P1647.old_state h4 h3 hy hz1 inj) hf hfe
      have h7 := P1647.old_under hu hd0 hc (by rw [P505.detachedCaller_disk]; exact h6)
      exact P1647.old_mem (P1647.old_state hc (Nat.zero_le _) (P874.requestState_zero hc) hz h7) h2 ⟨d, hd, rfl⟩

/-- **No state has a slot of the survivor and a new slot of the child on its boundary.** -/
theorem two_sides (U : Unique x q) (hn : Occurs q n) (ha : Occurs q a) {e : Ev x} {z y : PeelState (mp x)} {r : ℕ} (he : (mosaicTrace x n)[l]? = some e)
    (hz : mosaicState x n l = some z) (hy : mosaicState x a r = some y) {d d'} (h1 : d ∈ range e.after.disk.dart) (h2 : sideNumber d ∈ y.disk.boundary)
    (h1' : d' ∈ range e.child.dart) (h2' : sideNumber d' ∈ y.disk.boundary) (h3 : sideNumber d' ∉ z.disk.boundary) : False := by
  obtain ⟨c, hc⟩ := P1118.caller_of_trace he
  obtain ⟨c', hc'⟩ := P1118.caller_of_state hy
  obtain ⟨z', hz', -, -, sp, -⟩ := step_data hc he
  cases hz.symm.trans hz'
  have on : ∀ {u}, sideNumber u ∈ y.disk.boundary → u ∈ range y.disk.dart := fun h => by
    obtain ⟨u', hu', h⟩ := P1647.slot_of h; exact P656.sideNumber_injective h ▸ hu'
  have g := st_sub hc' _ ⟨y, hy, on h2⟩
  have g' := st_sub hc' _ ⟨y, hy, on h2'⟩
  have w := child_at hc he h1'
  have pos : 0 < (mosaicTrace x n).length := (Nat.zero_le l).trans_lt (List.getElem?_eq_some_iff.1 he).1
  rcases P865.nest U hn ha hc hc' with k | k | k
  · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨_, ⟨s, rfl⟩, hu⟩
    · refine h3 (old_slot hy hz pos (.inl ⟨rfl, ?_⟩) (sp.child h1') h2')
      by_contra h; exact disjoint_left.1 (at_st hc (not_le.1 h)) w ⟨y, hy, on h2'⟩
    · exact disjoint_left.1 sp.disj (in_child he hu hc' w g' g) h1
  · rcases Relation.ReflTransGen.cases_head k with rfl | ⟨_, ⟨s, rfl⟩, hu⟩
    · refine h3 (old_slot hy hz pos (.inl ⟨rfl, ?_⟩) (sp.child h1') h2')
      by_contra h; exact disjoint_left.1 (at_st hc (not_le.1 h)) w ⟨y, hy, on h2'⟩
    · obtain ⟨e', c'', -, he', -⟩ := P1514.below_birth hu hc
      exact h3 (old_slot hy hz ((Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 he').1) (.inr ⟨s, hu⟩) (sp.child h1') h2')
  · exact disjoint_left.1 k (st_sub hc _ (at_sub _ w)) g'

/-- No state has slots of both roots on its boundary. -/
theorem roots_apart {pair} (hp : embeddedCut (markedLoop x) = some pair) {y : PeelState (mp x)} {r : ℕ} (hy : mosaicState x a r = some y) {v v' : ℕ}
    (h1 : v ∈ pair.1.boundary) (h2 : v ∈ y.disk.boundary) (h1' : v' ∈ pair.2.boundary) (h2' : v' ∈ y.disk.boundary) : False := by
  obtain ⟨c, hc⟩ := P1118.caller_of_state hy
  have on : ∀ {v} {D : EmbeddedDisk (mp x)}, v ∈ D.boundary → v ∈ y.disk.boundary → ∃ d ∈ range D.dart, d ∈ nameDarts x a := fun h h' => by
    obtain ⟨d, hd, e⟩ := P1647.slot_of h
    obtain ⟨d', hd', e'⟩ := P1647.slot_of h'
    obtain rfl := P656.sideNumber_injective (e.trans e'.symm)
    exact ⟨d, hd, st_sub hc _ ⟨y, hy, hd'⟩⟩
  obtain ⟨d, hd, g⟩ := on h1 h2
  obtain ⟨d', hd', g'⟩ := on h1' h2'
  have hdis := (P874.central_split x hp).1
  rcases P865.under_root a with hu | hu
  · have := (P865.under_some hu hc).choose_spec.2 g'
    rw [(P865.root_darts hp).1] at this
    exact disjoint_left.1 hdis this hd'
  · have := (P865.under_some hu hc).choose_spec.2 g
    rw [(P865.root_darts hp).2] at this
    exact disjoint_left.1 hdis hd this
end callers

section scene
variable {S : Scene}

/-- **What a piece consumes** is on the boundary of one state of its caller. -/
theorem eats (hF : S.Fit) {k i r} (H : Num S k i r) (hr : (∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t) :
    ∃ l y, mosaicState S.real.sample r.address l = some y ∧ ∀ y' v b, (v,b) ∈ port S k false y' → v ∈ y.disk.boundary := by
  rcases hr with ⟨n, t, u, rfl⟩ | ⟨n, t, rfl⟩
  · obtain ⟨z, w, W⟩ := H.swept hF
    exact ⟨_, z, W.before, fun y' v b h => label_on W.before W.alive ((W.inp y' v b).1 h).2.1⟩
  · obtain ⟨z, hz, hp⟩ := (adm hF).alive i n t H.2
    have hz' : mosaicState S.real.sample n (pc S i (.terminal n t)).first = some z := hz
    obtain ⟨c, hc⟩ := P1118.caller_of_state hz'
    refine ⟨_, z, hz', fun y' v b h => ?_⟩
    have fb := fun v hv => P1312.frame_boundary hc hz' hp (v := v) hv
    rw [H.ports] at h
    simp only [Bool.false_eq_true, ite_false, MosaicPiece.inputs, request_eq, hz] at h
    split_ifs at h with h0
    · rcases y' with - | y'
      · simp only [List.getElem?_cons_zero, Option.getD_some] at h
        exact List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h)
      · simp at h
    · rcases y' with - | - | y'
      · simp only [List.getElem?_cons_zero, Option.getD_some] at h
        have h := List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 h)
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_reverse, List.not_mem_nil, or_false] at h
        rcases h with h | h | h
        · exact fb v (.inl h)
        · exact fb v (.inr (.inr ⟨.left, h⟩))
        · exact fb v (.inr (.inl h))
      · simp only [zero_add, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at h
        rcases P1649.mem_sideLabels.1 h with ⟨-, h⟩ | ⟨g, -, h⟩
        · exact fb v (.inl h)
        · exact fb v (.inr (.inr ⟨.right, List.mem_of_getElem? h⟩))
      · simp at h

/-- A line gives a label of the port which the piece consumes. -/
theorem line_label {k y : ℕ} {q : ℕ × ℕ} {σ w : ℤ} (h : Line S k y q σ w) :
    (∃ i r, Num S k i r ∧ ((∃ n t u, r = .sweep n t u) ∨ ∃ n t, r = .terminal n t)) ∧ ∃ y' v p b, (v,p) ∈ port S q.1 true q.2 ∧ (v,b) ∈ port S k false y' := by
  obtain ⟨y', z, hz, h⟩ := h
  obtain ⟨v, p, b, h1, h2, -⟩ := mem_values.1 hz
  refine ⟨?_, y', v, p, b, h1, h2⟩
  dsimp only at h
  split at h
  · next e => obtain ⟨i, H⟩ := num_of_request e; exact ⟨i, _, H, .inl ⟨_, _, _, rfl⟩⟩
  · next e => obtain ⟨i, H⟩ := num_of_request e; exact ⟨i, _, H, .inr ⟨_, _, rfl⟩⟩
  · exact h.elim

/-- The labels on the ports of a slice of a designated ring: outer ones are darts of the disk after the step, inner ones are darts of the child, new on its boundary. -/
theorem sliced_port {k i r z e s runs φ} (H : Num S k i r) (hr : isRing r = true) (L : Sliced S i r z e s runs φ) {y v p : ℕ} (h : (v,p) ∈ port S k true y) :
    (y = 0 ∧ ∃ d ∈ range e.after.disk.dart, sideNumber d = v) ∨ (y = 1 ∧ v ∉ z.disk.boundary ∧ ∃ d ∈ range e.child.dart, sideNumber d = v) := by
  have hout : (pc S i r).outputs = [((pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop true).filter (fun a => a.1 ∈ e.after.disk.boundary),
      (pc S i r).panel.interface (pc S i r).outerStart (pc S i r).outerStop false] := by
    unfold MosaicPiece.outputs
    rw [request_eq]
    cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> simp only [L.after]
  rw [H.ports, ite_eq_left rfl, hout, L.panel] at h
  rcases y with - | - | y
  · exact .inl ⟨rfl, P1647.slot_of (of_decide_eq_true (List.mem_filter.1 h).2)⟩
  · obtain ⟨j, ⟨-, -, ho⟩, hl⟩ := interface_iff.1 ⟨p, h⟩
    obtain ⟨h1, h2, -⟩ := P1343.label_sits L.valid L.face hl
    exact .inr ⟨rfl, h1.off, P1647.slot_of (h2 ho)⟩
  · simp at h

/-- The labels on the ports of a slice of the central ring. -/
theorem central_port {k i a b} (H : Num S k i (.central a b)) {pair} (hp : embeddedCut (markedLoop S.real.sample) = some pair) {y v p : ℕ}
    (h : (v,p) ∈ port S k true y) : (y = 0 ∧ v ∈ pair.1.boundary) ∨ (y = 1 ∧ v ∈ pair.2.boundary) := by
  have hpan : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
  have hout : (pc S i (.central a b)).outputs = [(centralPanel S.real.sample).interface (pc S i (.central a b)).outerStart (pc S i (.central a b)).outerStop true,
      (centralPanel S.real.sample).interface (pc S i (.central a b)).outerStart (pc S i (.central a b)).outerStop false] := by
    unfold MosaicPiece.outputs; rw [request_eq, hpan]
  have ht := (P1343.central_tidy hp).2.2
  rw [H.ports, ite_eq_left rfl, hout] at h
  rcases y with - | - | y
  · obtain ⟨j, ⟨-, -, ho⟩, hl⟩ := interface_iff.1 ⟨p, h⟩
    exact .inl ⟨rfl, (ht j v hl).1 ho⟩
  · obtain ⟨j, ⟨-, -, ho⟩, hl⟩ := interface_iff.1 ⟨p, h⟩
    exact .inr ⟨rfl, (ht j v hl).2 ho⟩
  · simp at h

/-- A flag of the central ring has no dart in a caller. -/
theorem central_off {φ} (R : Ringed (centralPanel S.real.sample) φ) (j b) {n : S12.Address} {l : ℕ} : .inl (φ j b) ∉ P872.At S.real.sample n l := by
  intro h
  obtain ⟨z, -, hz, -⟩ := id h
  obtain ⟨c, hc⟩ := P1118.caller_of_state hz
  obtain ⟨pair, hp⟩ := P865.cut_of hc
  obtain ⟨b', hb'⟩ := R.flag j
  have ht : triangleOf S.map (φ j b) = triangleOf S.map (φ j b') := by
    rcases Bool.eq_or_eq_not b b' with rfl | rfl
    · rfl
    · rw [R.half]; exact P70.triangleOf_seam _ _
  refine (P874.central_split _ hp).2.2.2 0 ((centralPanel S.real.sample).baseIndex j + 1) (φ j b) ?_ (P865.in_roots hp hc (st_sub hc _ (at_sub _ h)))
  exact P1312.slice_flag (Nat.zero_le _) (Nat.lt_succ_self _) hb' ht ⟨P874.centre, rfl⟩

/-- The flags of a slice of the central ring. -/
theorem central_flag {k i a b} (H : Num S k i (.central a b)) {φ} (R : Ringed (centralPanel S.real.sample) φ) {t} (h : ∃ c : Spot, c.1 = k ∧ S.flag c = some t) :
    ∃ j b, t = φ j b := by
  have ht := (H.place t).1 h
  have hpan : (pc S i (.central a b)).panel = centralPanel S.real.sample := by unfold MosaicPiece.panel; rw [request_eq]
  obtain ⟨u, hu, hut⟩ := ht
  replace ht : P2045.Side _ t := ⟨u, (P1856.raw_central (request_eq ..)).mem_iff.1 hu, hut⟩
  rw [hpan, R.side_iff] at ht
  obtain ⟨j, c, h, -⟩ := ht
  exact ⟨j, c, h⟩

/-- A slice of a designated ring and a slice of the central ring have no common loop. -/
theorem mixed (hF : S.Fit) {k i r k' i' a b} (H : Num S k i r) (hr : isRing r = true) {t t' : Fl S} (ht : ∃ c : Spot, c.1 = k ∧ S.flag c = some t)
    (H' : Num S k' i' (.central a b)) (ht' : ∃ c : Spot, c.1 = k' ∧ S.flag c = some t') (hs : P2132.Same S t t') : False := by
  obtain ⟨φ, R⟩ := central_ringed S.real.sample
  obtain ⟨z, e, s, runs, ψ, L⟩ := H.sliced hF hr
  obtain ⟨j1, b1, h1, -⟩ := (L.side t).1 ((H.place t).1 ht)
  obtain ⟨j2, b2, h2⟩ := stay R hs.symm (central_flag H' R ht')
  have o := (ring_off L.state L.trace L.face L.ringed j1 b1).1
  rw [← h1, h2] at o
  exact central_off R j2 b2 o

/-- **`P2132.OneSide` for every scene which fits.** -/
theorem one_side (hF : S.Fit) : P2132.OneSide S := by
  rintro k y ⟨⟨i, c⟩, σ, w⟩ ⟨⟨i', c'⟩, σ', w'⟩ p p' t t' hl hl' ⟨r, e1, hr⟩ ⟨r', e1', hr'⟩ ht ht' hs
  dsimp only at *
  obtain ⟨⟨ik, rk, K, hk⟩, y1, v, b, b1, g1, g2⟩ := line_label hl
  obtain ⟨-, y1', v', b', b1', g1', g2'⟩ := line_label hl'
  obtain ⟨m, Y, hY, hE⟩ := eats hF K hk
  replace g2 := hE _ _ _ g2
  replace g2' := hE _ _ _ g2'
  obtain ⟨j, H⟩ := num_of_request e1
  obtain ⟨j', H'⟩ := num_of_request e1'
  have U := (adm hF).unique
  have hK : Occurs (rq S) rk.address := K.occurs (hk.imp id .inl)
  rcases hr with hr | ⟨a, b, rfl⟩ <;> rcases hr' with hr' | ⟨a', b', rfl⟩
  · obtain ⟨z, e, s, runs, ψ, L⟩ := H.sliced hF hr
    obtain ⟨z', e', s', runs', ψ', L'⟩ := H'.sliced hF hr'
    obtain ⟨j1, b1, h1, -⟩ := (L.side t).1 ((H.place t).1 ht.1)
    obtain ⟨j2, b2, h2, -⟩ := (L'.side t').1 ((H'.place t').1 ht'.1)
    obtain ⟨j3, b3, h3⟩ := stay L.ringed hs ⟨j1, b1, h1⟩
    obtain ⟨o1, o2⟩ := ring_off L.state L.trace L.face L.ringed j3 b3
    obtain ⟨o1', o2'⟩ := ring_off L'.state L'.trace L'.face L'.ringed j2 b2
    rw [← h3] at o1 o2
    rw [← h2] at o1' o2'
    have hn := H.occurs (.inr (.inr hr))
    obtain ⟨u1, u2⟩ := step_unique U hn (H'.occurs (.inr (.inr hr'))) L.trace L'.trace o1 o2 o1' o2'
    have k1 := L'.state
    have k2 := L'.trace
    rw [← u1, ← u2] at k1 k2
    cases L.state.symm.trans k1
    cases L.trace.symm.trans k2
    rcases sliced_port H hr L g1 with ⟨rfl, d, a1, rfl⟩ | ⟨rfl, a0, d, a1, rfl⟩ <;> rcases sliced_port H' hr' L' g1' with ⟨rfl, d', a1', rfl⟩ | ⟨rfl, a0', d', a1', rfl⟩
    · rfl
    · exact (two_sides U hn hK L.trace L.state hY a1 g2 a1' g2' a0').elim
    · exact (two_sides U hn hK L.trace L.state hY a1' g2' a1 g2 a0).elim
    · rfl
  · exact (mixed hF H hr ht.1 H' ht'.1 hs).elim
  · exact (mixed hF H' hr' ht'.1 H ht.1 hs.symm).elim
  · obtain ⟨c, hc⟩ := P1118.caller_of_state hY
    obtain ⟨pair, hp⟩ := P865.cut_of hc
    rcases central_port H hp g1 with ⟨rfl, a1⟩ | ⟨rfl, a1⟩ <;> rcases central_port H' hp g1' with ⟨rfl, a1'⟩ | ⟨rfl, a1'⟩
    · rfl
    · exact (roots_apart hp hY a1 g2 a1' g2').elim
    · exact (roots_apart hp hY a1' g2' a1 g2).elim
    · rfl
end scene

/-- **`P2132.Gap4`.** -/
theorem Gap4_of : CriticalFK.P2132.Gap4 := fun _ _ hF _ => one_side hF

end CriticalFK.P2227
#print axioms CriticalFK.P2227.Gap4_of
