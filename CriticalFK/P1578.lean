import CriticalFK.P1578Own

/-! P1578: every step of a named caller is in a sweep, after a terminal, designated or a bridge; the
detached disk of the last two kinds has no triangle or is a named caller. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1578
open I01 S03 P873 P872 P865

theorem under_append {e : S12.Address} (he : e ≠ []) (s : List ℕ) : Under e (e ++ s) := by
  induction s using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .refl
  | append_singleton s i ih =>
    refine ih.tail ⟨i, ?_⟩
    unfold child
    rw [ite_eq_right (by simp [he]), List.append_assoc]

theorem under_nil_head {a : S12.Address} (h : Under [] a) : a.head? ≠ some 0 := by
  induction h with
  | refl => simp
  | @tail u v _ hv ih =>
    obtain ⟨s, rfl⟩ := hv
    unfold child
    split_ifs with h
    · simp
    · cases u with
      | nil => exact (h rfl).elim
      | cons i l => simpa using ih

theorem not_both {a : S12.Address} (h : Under [] a) (h' : Under [0] a) : False := by
  refine under_nil_head h ?_
  have := h'.length.2
  cases a with
  | nil => simp at this
  | cons i l => simpa using this

theorem under_of {e a : S12.Address} (h : a = e ∨ P594.Above e a) : Under e a := by
  rcases h with rfl | ⟨rfl, -, h⟩ | ⟨h, ⟨s, rfl⟩, -⟩
  · exact .refl
  · refine (under_root a).resolve_right fun h' => h ?_
    have := h'.length.2
    cases a with
    | nil => simp at this
    | cons i l => simpa using this
  · exact under_append h s

theorem above_child (e : S12.Address) (s : ℕ) : P594.Above e (child e s) := by
  by_cases he : e = []
  · subst he; exact .inl ⟨rfl, by simp [child], by simp [child]⟩
  · refine .inr ⟨he, ⟨[s], by simp [child, he]⟩, fun h => ?_⟩
    have := congrArg List.length h
    rw [child_length] at this; omega

theorem names_of {c : FiniteChartCode} {f : S12.Address} {r} (hr : r ∈ reqs c) (hh : P1163.holds r = true)
    (h : Under f r.address) : f ∈ P1163.names c := by
  simp only [P1163.names, List.mem_toFinset, List.mem_cons, List.mem_flatMap, List.mem_filter, List.mem_inits]
  exact .inr (.inr ⟨r, ⟨hr, hh⟩, h.length.2 ▸ List.take_prefix _ _⟩)

variable {x : PalmSample} {P : ℝ} {m : MosaicMarks} {q : MosaicRequests}

/-- A root, or some piece below e contains a flag. -/
def Marked (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (e : S12.Address) : Prop :=
  e = [] ∨ e = [0] ∨ ∃ (i : ℕ) (r : MosaicRequest) (t : _), q[i]? = some r ∧ ¬ IsCentral r ∧ Under e r.address ∧
    rng x t ⊆ (readMosaicPiece x P q m i r).cell

theorem piece_dart {i : ℕ} {r : MosaicRequest} (hc0 : ¬ IsCentral r)
    (hv : (readMosaicPiece x P q m i r).Valid P q m) {t} (h : rng x t ⊆ (readMosaicPiece x P q m i r).cell) :
    .inl t ∈ nameDarts x r.address := by
  obtain ⟨c, hc⟩ := caller_of hv hc0
  have hh := (piece_whole hc0 hv (h ⟨P874.centre, rfl⟩)).2
  rcases piece_steps hh hv h with ⟨-, -, -, l, -, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, -, h, -⟩
  · exact st_sub hc _ (at_sub _ h)
  · exact st_sub hc _ h
  · exact st_sub hc _ (at_sub _ h)

theorem caller_exists (A : Adm x P q m) {e : S12.Address} (he : Marked x P q m e) :
    ∃ d, mosaicCaller x e = some d := by
  have roots : ∃ pair, embeddedCut (markedLoop x) = some pair := by
    obtain ⟨y⟩ : Nonempty (ST1.Flag (ST4.size x.1)) := ⟨x.2.2⟩
    obtain ⟨i, r, hr, -⟩ := A.cover (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val y P874.centre)
    have hv := A.valid i r hr
    by_cases hc : IsCentral r
    · obtain ⟨t, u, rfl⟩ := hc
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hv.2.1
      change mosaicState x [] 0 = some z at hz
      cases hn : mosaicCaller x [] with
      | none => simp [mosaicState, hn] at hz
      | some c => exact cut_of hn
    · exact cut_of (caller_of hv hc).choose_spec
  obtain ⟨pair, hp⟩ := roots
  rcases he with rfl | rfl | ⟨i, r, t, hr, hc, hu, -⟩
  · exact ⟨freshCaller x.2.1 pair.1 true, by simp [mosaicCaller, hp]⟩
  · exact ⟨freshCaller x.2.1 pair.2 true, by simp [mosaicCaller, hp, descendMosaicCaller]⟩
  · obtain ⟨d, hd⟩ := caller_of (A.valid i r hr) hc
    obtain ⟨c, hc, -⟩ := under_some hu hd
    exact ⟨c, hc⟩

/-- Pieces above a marked caller hold no flag of it. -/
theorem no_above (A : Adm x P q m) {e a : S12.Address} (he : Marked x P q m e) (hu : Under a e) (hne : a ≠ e)
    {i : ℕ} {r : MosaicRequest} (hr : q[i]? = some r) (hh : P1163.holds r = true) (ha : r.address = a) {t}
    (ht : rng x t ⊆ (readMosaicPiece x P q m i r).cell) (hte : .inl t ∈ nameDarts x e) : False := by
  obtain ⟨d, hd⟩ := caller_exists A he
  rcases he with rfl | rfl | ⟨i', r', t', hr', hc', hu', ht'⟩
  · exact hne (List.length_eq_zero_iff.mp (Nat.le_zero.mp hu.length.1))
  · have h1 := hu.length
    rcases a with - | ⟨j, l⟩
    · exact not_both hu .refl
    · have h2 : l = [] := List.length_eq_zero_iff.mp (by simpa using h1.1)
      subst h2
      exact hne (by simpa using h1.2.symm)
  subst ha
  rcases Relation.ReflTransGen.cases_head hu with h | ⟨w, ⟨s, rfl⟩, hw⟩
  · exact hne h
  obtain ⟨d1, hd1, hsub⟩ := under_some hw hd
  obtain ⟨c, hc, -⟩ := under_some (.single ⟨s, rfl⟩) hd1
  obtain ⟨l, e', he', -, hn, hat⟩ := child_darts hd1
  rw [hn] at hsub
  have hv' := A.valid i' r' hr'
  obtain ⟨-, -, hsub'⟩ := under_some hu' (caller_of hv' hc').choose_spec
  have h' : .inl t' ∈ range e'.child.dart := hsub (hsub' (piece_dart hc' hv' ht'))
  have h : .inl t ∈ range e'.child.dart := hsub hte
  obtain ⟨z, hz, hev, hx, hsp, -⟩ := step_data hc he'
  have hii : i ≠ i' := by
    rintro rfl
    obtain rfl := Option.some.inj (hr.symm.trans hr')
    have h1 := hu'.length
    have h2 := hu.length
    have h3 := h2.2
    rw [List.take_of_length_le h1.1] at h3
    exact hne h3.symm
  refine (A.apart i r i' r' hr hr' hii).2 t' ⟨?_, ht'⟩
  rcases piece_steps hh (A.valid i r hr) ht with ⟨u, v, hq, l1, h1, h2, h3⟩ | ⟨u, hq, h3⟩ | ⟨-, e1, h1, h2, h3⟩
  · obtain rfl : l1 = l := by
      by_contra hl
      exact Set.disjoint_left.mp (at_disj hc hl) h3 (hat h)
    have hcov := (exact_event hx hev).1.good.range_subset h'
    generalize hb : r.address = b at *
    subst hq
    exact (hcov.trans subset_union_left).trans (sweep_covers hc P q m i u v h1 h2 he' hz)
  · obtain ⟨w, hw, h4⟩ := h3
    have hle : (readMosaicPiece x P q m i r).first ≤ l := by
      by_contra hl
      exact Set.disjoint_left.mp (at_st hc (not_le.mp hl)) (hat h) ⟨w, hw, h4⟩
    have h5 : .inl t' ∈ range w.disk.dart := (state_anti hc hle hw hz).2 (hsp.child h')
    have h6 := (state_anti hc (Nat.zero_le _) (P874.requestState_zero hc) hw).1.good.range_subset h5
    generalize hb : r.address = b at *
    subst hq
    change rng x t' ⊆ ((mosaicState x b (readMosaicPiece x P q m i (.terminal b u)).first).map (·.disk.cell)).getD ∅
    rw [hw]
    exact h6
  · by_cases hl : (readMosaicPiece x P q m i r).first = l
    · rw [hl] at h1
      obtain rfl := Option.some.inj (h1.symm.trans he')
      exact (h3 h).elim
    · exact (Set.disjoint_left.mp (at_disj hc hl) h2 (hat h)).elim

/-- The piece which holds a flag that step `k` of the caller `e` takes off. -/
theorem owner (A : Adm x P q m) {e : S12.Address} (he : Marked x P q m e) {d} (hd : mosaicCaller x e = some d)
    {k : ℕ} {ev} (hev : (mosaicTrace x e)[k]? = some ev) {t} (ht : .inl t ∈ At x e k) :
    ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ P1163.holds r = true ∧
      ((∃ u v, r = .sweep e u v ∧ (readMosaicPiece x P q m i r).first ≤ k ∧ k < (readMosaicPiece x P q m i r).last) ∨
       (∃ u, r = .terminal e u ∧ (readMosaicPiece x P q m i r).first ≤ k) ∨
       (r.isJump = true ∧ r.address = e ∧ (readMosaicPiece x P q m i r).first = k ∧ .inl t ∉ range ev.child.dart) ∨
       ∃ s d', Under (child e s) r.address ∧ mosaicCaller x (child e s) = some d' ∧
         .inl t ∈ range ev.child.dart ∧ d' = detachedCaller x.2.1 d ev) := by
  have hte : .inl t ∈ nameDarts x e := st_sub hd _ (at_sub _ ht)
  obtain ⟨i, r, hr, hy⟩ := A.cover (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre)
  have hv := A.valid i r hr
  have hc0 : ¬ IsCentral r := by
    rintro ⟨u, v, rfl⟩
    obtain ⟨pair, hp⟩ := cut_of hd
    exact (P874.central_split x hp).2.2.2 _ _ t hy (in_roots hp hd hte)
  obtain ⟨hw, hh⟩ := piece_whole hc0 hv hy
  have hta := piece_dart hc0 hv hw
  obtain ⟨c', hc'⟩ := caller_of hv hc0
  have hocc : Occurs q r.address := ⟨r, List.mem_of_getElem? hr, hc0, .refl⟩
  have hroot : ∀ pair, embeddedCut (markedLoop x) = some pair → Disjoint (nameDarts x []) (nameDarts x [0]) := by
    intro pair hp
    rw [(root_darts hp).1, (root_darts hp).2]; exact (P874.central_split x hp).1
  have hnest : Under e r.address ∨ Under r.address e := by
    obtain ⟨pair, hp⟩ := cut_of hd
    rcases id he with rfl | rfl | ⟨i', r', -, hr', hc1, hu', -⟩
    · exact .inl ((under_root r.address).resolve_right fun h =>
        Set.disjoint_left.mp (hroot pair hp) hte ((under_some h hc').choose_spec.2 hta))
    · exact .inl ((under_root r.address).resolve_left fun h =>
        Set.disjoint_left.mp (hroot pair hp) ((under_some h hc').choose_spec.2 hta) hte)
    · rcases nest A.unique ⟨r', List.mem_of_getElem? hr', hc1, hu'⟩ hocc hd hc' with h | h | h
      · exact .inl h
      · exact .inr h
      · exact (Set.disjoint_left.mp h hte hta).elim
  refine ⟨i, r, hr, hh, ?_⟩
  by_cases hea : r.address = e
  · subst hea
    rcases piece_steps hh hv hw with ⟨u, v, hq, l, h1, h2, h3⟩ | ⟨u, hq, h3⟩ | ⟨hj, e1, h1, h2, h3⟩
    · obtain rfl : l = k := by
        by_contra hl
        exact Set.disjoint_left.mp (at_disj hd hl) h3 ht
      exact .inl ⟨u, v, hq, h1, h2⟩
    · refine .inr (.inl ⟨u, hq, ?_⟩)
      by_contra hl
      exact Set.disjoint_left.mp (at_st hd (not_le.mp hl)) ht h3
    · have hl : (readMosaicPiece x P q m i r).first = k := by
        by_contra hl
        exact Set.disjoint_left.mp (at_disj hd hl) h2 ht
      rw [hl] at h1
      obtain rfl := Option.some.inj (h1.symm.trans hev)
      exact .inr (.inr (.inl ⟨hj, rfl, hl, h3⟩))
  · rcases hnest with h | h
    swap
    · exact (no_above A he h hea hr hh rfl hw hte).elim
    rcases Relation.ReflTransGen.cases_head h with h | ⟨w, ⟨s, rfl⟩, hu⟩
    · exact (hea h.symm).elim
    obtain ⟨d', hd', hsub⟩ := under_some hu hc'
    obtain ⟨f, κ, r0, l, e', -, -, he', hde, -⟩ := child_data hd'
    have hdet : ∃ (l : ℕ) (e' : PeelEvent (ST1.representative x.2.1.1.1)), (mosaicTrace x e)[l]? = some e' ∧ d' = detachedCaller x.2.1 d e' := by
      have h1 := hd'
      rw [mosaicCaller_child, hd] at h1
      simp only [Option.bind_some] at h1
      unfold descendMosaicCaller at h1
      obtain ⟨⟨f, q, r⟩, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      dsimp only at h1
      split_ifs at h1
      obtain ⟨j, -, h1⟩ := Option.bind_eq_some_iff.mp h1
      obtain ⟨e1, he1, h1⟩ := Option.bind_eq_some_iff.mp h1
      cases h1
      exact ⟨j, e1, by rw [mosaicTrace, hd]; exact he1, rfl⟩
    clear he' hde
    obtain ⟨l, e', he', hde⟩ := hdet
    have h1 : .inl t ∈ range e'.child.dart := by
      have := hsub hta
      rwa [nameDarts_eq hd', hde, P505.detachedCaller_disk] at this
    obtain rfl : l = k := by
      by_contra hl
      exact Set.disjoint_left.mp (at_disj hd hl) (child_at hd he' h1) ht
    obtain rfl := Option.some.inj (he'.symm.trans hev)
    exact .inr (.inr (.inr ⟨s, d', hu, hd', h1, hde⟩))

/-- A face step takes off a flag which is not in the detached disk. -/
theorem ring_flag {e : S12.Address} {d} (hd : mosaicCaller x e = some d) {k : ℕ} {ev}
    (hev : (mosaicTrace x e)[k]? = some ev) {s runs} (hs : ev.step = .face s runs) :
    ∃ t, .inl t ∈ At x e k ∧ .inl t ∉ range ev.child.dart := by
  obtain ⟨z, hz, hv, hx, -, -⟩ := step_data hd hev
  have hface : EmbeddedFace x.2.1 z s runs ev.child ev.after.disk := by
    have h := hv.2.2.2.2
    rw [hs] at h
    cases hi : ev.instruction with
    | bridge => rw [hi] at h; exact h.elim
    | face => rw [hi] at h; exact h.2.2.1
  obtain ⟨-, -, -, g, hg1, hg2, hg3, -, -, i, -⟩ := hface
  have hex : ∃ g, FacePanelIdentification x.2.1 z s runs ev.child ev.after.disk g := ⟨g, hg1, hg2, hg3⟩
  have key : ∀ r : RingPanel (ST1.representative x.2.1.1.1), r = facePanel x.2.1 z ev →
      ∃ i u, r.flag i = some u := by
    intro r hr
    rcases ev with ⟨st, ins, C, E⟩
    dsimp only at hs hex
    subst hs
    simp only [facePanel, dite_eq_left hex] at hr
    subst hr
    obtain ⟨⟨-, -, hcr, -⟩, -, -⟩ := hex.choose_spec
    obtain ⟨u, hu⟩ := (hx.2.1 _).1 ((hcr (.inr (i, (runWord s runs)[i]))).1 trivial)
    exact ⟨i, u, by dsimp only; rw [hu]; rfl⟩
  obtain ⟨j, u, hu⟩ := key _ rfl
  refine ⟨u, exposed_at hd hev hz ?_⟩
  unfold exposedOperation
  rw [hs]
  exact .inl (mem_iUnion₂.mpr ⟨u, ⟨j, Nat.zero_le _, panel_bound hs j, u, hu, rfl⟩, P874.centre, rfl⟩)

theorem child_flag {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Exact D)
    (h : diskVolume D.filling.2 ≠ 0) : ∃ t, .inl t ∈ range D.dart := by
  by_contra hn
  have : IsEmpty {a : DiskDart D.filling.2 // diskCrossed D.filling.2 a} :=
    ⟨fun a => hn (((hD.2.1 a.1).1 a.2).imp fun t ht => ⟨a.1, ht⟩)⟩
  have h1 := P84.crossed_card D.filling.2
  rw [Nat.card_of_isEmpty] at h1
  omega

theorem Gap1_of : CriticalFK.P1163.Gap1 := by
  intro c x P m _ _ hR e he hH
  have A : Adm x P (reqs c) m := adm_of hR.1
  have mem : ∀ {i r}, (reqs c)[i]? = some r →
      readMosaicPiece x P (reqs c) m i r ∈ finiteMosaicPieces x P c.key.requests m := by
    intro i r hr
    refine List.mem_of_getElem? (i := i) ?_
    rw [pieces_get, pieceAt, hr]; rfl
  have hM : Marked x P (reqs c) m e := by
    refine hH.imp id (Or.imp id ?_)
    rintro ⟨p, hp, h1, h2, t, ht⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    rw [pieces_get, pieceAt] at hi
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [request_eq] at h1 h2
    exact ⟨i, r, t, hr, fun ⟨u, v, h⟩ => h1 u v h, under_of h2, ht⟩
  obtain ⟨d, hd⟩ := caller_exists A hM
  refine ⟨d, hd, fun k ev hev => ?_⟩
  obtain ⟨z, -, hv, hx, -, -⟩ := step_data hd hev
  -- the ring
  by_cases h1 : ∃ p ∈ finiteMosaicPieces x P c.key.requests m, ∃ t u, p.request = .sweep e t u ∧
      p.first ≤ k ∧ k < p.last
  · exact .inl h1
  by_cases h2 : ∃ p ∈ finiteMosaicPieces x P c.key.requests m, ∃ t, p.request = .terminal e t ∧ p.first ≤ k
  · exact .inr (.inl h2)
  refine .inr (.inr ⟨?_, ?_⟩)
  · cases hs : ev.step with
    | bridge s j => exact .inr ⟨s, j, rfl⟩
    | face s runs =>
      left
      obtain ⟨t, ht, ht'⟩ := ring_flag hd hev hs
      obtain ⟨i, r, hr, -, ⟨u, v, h, h3⟩ | ⟨u, h, h3⟩ | ⟨hj, ha, hf, -⟩ | ⟨_, _, -, -, h, -⟩⟩ := owner A hM hd hev ht
      · exact (h1 ⟨_, mem hr, u, v, by rw [request_eq, h], h3⟩).elim
      · exact (h2 ⟨_, mem hr, u, by rw [request_eq, h], h3⟩).elim
      · exact ⟨_, mem hr, by rw [request_eq, hj], by rw [request_eq, ha], hf⟩
      · exact (ht' h).elim
  · by_cases h0 : diskVolume ev.child.filling.2 = 0
    · exact .inl (by rw [h0]; exact Nat.zero_le _)
    right
    obtain ⟨t, ht⟩ := child_flag (exact_event hx hv).1 h0
    obtain ⟨i, r, hr, hh, ⟨u, v, h, h3⟩ | ⟨u, h, h3⟩ | ⟨-, -, -, h⟩ | ⟨s, d', hu, hd', -, rfl⟩⟩ :=
      owner A hM hd hev (child_at hd hev ht)
    · exact (h1 ⟨_, mem hr, u, v, by rw [request_eq, h], h3⟩).elim
    · exact (h2 ⟨_, mem hr, u, by rw [request_eq, h], h3⟩).elim
    · exact (h ht).elim
    · exact ⟨child e s, names_of (List.mem_of_getElem? hr) hh hu, above_child e s, child_length e s, hd'⟩

end CriticalFK.P1578
#print axioms CriticalFK.P1578.Gap1_of
