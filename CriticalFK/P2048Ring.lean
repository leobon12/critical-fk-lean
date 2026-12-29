import CriticalFK.P2048Read

/-! P2048: `ring_read`. In every scene which fits, `ringAt` gives the places on the ring around the disk number e and nothing else, and the side of the disk which it names
is the next rim side below the triangle of the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2048
open I01 S03 P1856 P872 P2051 P2138

variable {S : Scene}

/-- **The disk number e, if it is cut off by a sweep.** -/
theorem sweep_data (hF : S.Fit) {e : ℕ} (h : (blockDiskAt (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks) e).2.1 = true) :
    ∃ (k i : ℕ) (a : S12.Address) (t u : MosaicTime) (p : MosaicPiece S.real.sample) (ev : PeelEvent S.map) (s : ℕ), S.piece k = some p ∧ p.request = .sweep a t u ∧
      p = readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.sweep a t u) ∧ p.events[s]? = some ev ∧
      P2046.diskOf S e = some ev.child ∧ P1856.rawSides p = p.sides ∧ ringAt S.data e = ringSlots k (p.events.map eventDecoration) s ev.child.filling ∧
      ∀ i n, OnRing e S i n → S.piece i = some p ∧ ∃ z, p.eventBefore s = some z ∧ ∃ b ∈ (facePanel S.real.sample.2.1 z ev).sides 0 (facePanel S.real.sample.2.1 z ev).outer,
        p.sides[n]? = some b := by
  set A := actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks with hA
  have h0 : rawDisks S.data.2 = blockDisks A := raw_disks A
  have hK : kindsOf S.data.1 = blockKinds ⟨S.code,S.block⟩ := kinds_number _
  have hi : ¬ (blockDisks A).length ≤ e := fun hi => by
    unfold blockDiskAt at h
    rw [List.getElem?_eq_none hi] at h
    cases h
  have h1 : (blockDisks A)[e]? = some (blockDiskAt A e) := by
    unfold blockDiskAt
    rw [List.getElem?_eq_getElem (by omega)]; rfl
  have hdisk := P1340.actualDisk_iff (c := S.code) (b := S.block) (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) hi
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hr⟩ | ⟨r, s, hr⟩
  · rw [hA, hr] at h; cases h
  replace h1 := h1.trans (congrArg some hr)
  have hs : (compiledLayout S.code S.block).sweeps[r.val]? = some (compiledLayout S.code S.block).sweeps[r] := List.getElem?_eq_getElem r.isLt
  obtain ⟨k, i, a, t, u, g1, g2, g3, g5⟩ := sweep_place hF hs
  have g4 := P1159.piece_at (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3
  have g6 := P865.sweep_value (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) g3 rfl
  rw [← g5] at g6
  set p := readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.sweep a t u) with hp
  have hq : p.request = .sweep a t u := P562.readMosaicPiece_request ..
  obtain ⟨p', ev, g7, g8, g9⟩ := P1340.sweep_length (c := S.code) (x := S.real.sample) (P := S.real.scale) (m := S.real.marks) s.val s.isLt
  obtain rfl : p' = p := Option.some.inj (g7.symm.trans g6)
  have hD' : P2046.diskOf S e = some ev.child := (hdisk _).2 (by
    rw [hr]
    simp only [ite_true, hs, Option.bind_some, g6, g8])
  have hfill : (A.1.1.1.2 r s).2.2 = ev.child.filling := g9
  have hword : S.data.2.1.getD r [] = p.events.map eventDecoration := by
    have w1 : S.data.2.1[r.val]? = some (List.ofFn (A.1.1.1.2 r)) := by
      change (List.ofFn fun i => List.ofFn (A.1.1.1.2 i))[r.val]? = _
      rw [List.getElem?_ofFn, dite_eq_left r.isLt]
    have w2 : List.ofFn (A.1.1.1.2 r) = actualSweep S.real.sample S.real.scale S.code.key.requests S.real.marks (compiledLayout S.code S.block).sweeps[r] :=
      List.ofFn_getElem
    rw [List.getD_eq_getElem?_getD, w1, Option.getD_some, w2]
    simp only [actualSweep, g6, Option.map_some, Option.getD_some]
  have hraw : P1856.rawSides p = p.sides := by simp only [P1856.rawSides, hq]
  rw [hfill] at h1
  refine ⟨k, i, a, t, u, p, ev, s, (piece_of g2).trans g4, hq, hp, g8, hD', hraw, ?_, ?_⟩
  · unfold ringAt
    rw [h0, h1, hK]
    simp only [g1, hword]
  · rintro i' n ⟨-, p₁, f1, ⟨s₁, f2, f3⟩, z, v, b, f4, f5, f6, f7⟩
    rw [← hA, hr] at f2 f4 f5
    dsimp only at f2 f4 f5
    cases hs.symm.trans f2
    cases g6.symm.trans f3
    cases g8.symm.trans f5
    exact ⟨f1, z, f4, b, f6, hraw ▸ f7⟩

/-- **The places on the ring.** -/
theorem ring_read (hF : S.Fit) (e : ℕ) :
    (∀ q ∈ ringAt S.data e, ∀ t, S.flag (q.1.1,q.1.2,false) = some t → ∃ D s', P2046.diskOf S e = some D ∧ D.sides[q.2]? = some s' ∧ Over S D t s') ∧
    ∀ i n t, OnRing e S i n → S.flag (i,n,false) = some t → ∃ D, P2046.diskOf S e = some D ∧ (0 < D.filling.1 → ∃ n', ((i,n),n') ∈ ringAt S.data e) := by
  by_cases h : (blockDiskAt (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks) e).2.1 = true
  swap
  · refine ⟨fun q hq => ?_, fun i n t hR => absurd hR.1 h⟩
    exfalso
    unfold ringAt at hq
    rw [show rawDisks S.data.2 = _ from raw_disks (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks)] at hq
    unfold blockDiskAt at h
    cases hb : (blockDisks (actualBlockAtom S.code S.block S.real.sample S.real.scale S.real.marks))[e]? with
    | none => rw [hb] at hq; simp at hq
    | some d =>
      obtain ⟨D, b, r, s⟩ := d
      rw [hb] at hq h
      cases b
      · simp at hq
      · exact h rfl
  obtain ⟨k, j, a, t₀, u₀, p, ev, s, g1, hr, hp, he, hD, hraw, hring, hon⟩ := sweep_data hF h
  obtain ⟨z, H⟩ := step_of hp he
  have hw : (((p.events.map eventDecoration)[s]?).map fun a : S08.RawMove × StepDecoration => ringWord a.2.1).getD [] = ringWord ev.step := by
    rw [List.getElem?_map, he]; rfl
  have hact := active_length (P874.active_boundary H.valid.1) H.valid.1.1
  -- the side number q of the ring
  have side : ∀ {sd runs}, ev.step = .face sd runs → ∀ l, l < (runWord sd runs).length → ∀ {L : List (TutteSide S.map)},
      (facePanel S.real.sample.2.1 z ev).sides 0 (facePanel S.real.sample.2.1 z ev).outer = L → L.length = (runWord sd runs).length →
        (P2046.stepSides (some z) ev (facePanel S.real.sample.2.1))[1 + l]? = L[l]? := by
    intro sd runs hs l hl L hL hlen
    unfold P2046.stepSides
    simp only [hs, hL]
    rw [List.append_assoc, List.getElem?_append_right (by omega), hact, Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
  constructor
  · intro q hq t ht
    rw [hring] at hq
    obtain ⟨l, h1, h2, h3, h4⟩ := (mem_slots hw).1 hq
    obtain ⟨p', f1, f2⟩ := flag_side ht
    rw [h4] at f1 f2
    obtain rfl : p = p' := Option.some.inj (g1.symm.trans f1)
    rw [hraw] at f2
    have h5 : ev.child.sides[q.2]? = some (ev.child.sides[q.2]'(by rw [sides_length]; exact h2)) := List.getElem?_eq_getElem _
    refine ⟨ev.child, _, hD, h5, z, ev, rfl, H.exact, (state_fair H.state).turn, ?_⟩
    cases hs : ev.step with
    | bridge sd m => rw [hs] at h1; exact absurd h1 (Nat.not_lt_zero _)
    | face sd runs =>
      rw [hs] at h1 h3
      obtain ⟨u, hu, hm⟩ := ring_sides H.exact H.valid hs
      have h6 := side hs l h1 hu (by simp)
      have h0 : ((List.finRange (runWord sd runs).length).map fun i => (.inl (u i) : TutteSide S.map))[l]? = some (.inl (u ⟨l, h1⟩)) := by
        have h9 : (List.finRange (runWord sd runs).length)[l]? = some ⟨l, h1⟩ := by
          rw [List.getElem?_eq_getElem (by rw [List.length_finRange]; exact h1), List.getElem_finRange]; rfl
        rw [List.getElem?_map, h9]; rfl
      rw [h0] at h6
      have h7 := (sweep_get hr hp (base (p.events.map eventDecoration) s + (1 + l)) _).2 ⟨s, z, ev, 1 + l, H, h6, rfl⟩
      have h8 := Sum.inl.inj (Option.some.inj (h7.symm.trans f2))
      rw [← h8]
      exact hm ⟨l, h1⟩ q.2 _ h3 h5
  · intro i n t hR ht
    refine ⟨ev.child, hD, fun hpos => ?_⟩
    obtain ⟨p', f1, f2⟩ := flag_side ht
    obtain ⟨f3, z', f4, b, f5, f6⟩ := hon i n hR
    obtain rfl : p = p' := Option.some.inj (f3.symm.trans f1)
    obtain rfl : z = z' := Option.some.inj (H.before.symm.trans f4)
    obtain rfl : k = i := one_piece hF g1 f3 f2 f2
    rw [hraw, f6] at f2
    obtain rfl := Option.some.inj f2
    cases hs : ev.step with
    | bridge sd m =>
      exfalso
      have : facePanel S.real.sample.2.1 z ev = emptyPanel _ := by unfold facePanel; rw [hs]
      rw [this] at f5
      simp [RingPanel.sides, emptyPanel] at f5
    | face sd runs =>
      -- the place n is a place of the step s
      obtain ⟨i', z₁, e₁, l, H₁, h1, h2⟩ := (sweep_get hr hp _ _).1 f6
      obtain ⟨c, hc⟩ := P1118.caller_of_trace H.trace
      have off : ∀ {z : PeelState S.map} {e i}, Step p a i z e → (.inl t : TutteSide S.map) ∉ z.activeSides := fun H => active_base (P874.active_boundary H.valid.1) H.exact
      have h3 : (.inl t : TutteSide _) ∈ At S.real.sample a (p.first + s) \ range ev.child.dart :=
        exposed_at hc H.trace H.state (ring_side ⟨sd, runs, hs, f5⟩ ⟨_, rfl⟩)
      have h4 : (.inl t : TutteSide _) ∈ At S.real.sample a (p.first + i') := by
        rcases (step_get H₁ _ _).1 h1 with ⟨-, h5 | ⟨s₁, r₁, h6, h5⟩, -⟩ | ⟨l', -, h5⟩
        · exact absurd h5 (off H₁)
        · exact (exposed_at hc H₁.trace H₁.state (ring_side ⟨s₁, r₁, h6, h5⟩ ⟨_, rfl⟩)).1
        · exact child_at hc H₁.trace (P2138.mem_sides.1 (List.mem_of_getElem? h5))
      obtain rfl : i' = s := by
        by_contra hik
        exact disjoint_left.1 (at_disj hc (show p.first + i' ≠ p.first + s by omega)) h4 h3.1
      obtain rfl : e₁ = ev := Option.some.inj (H₁.event.symm.trans he)
      obtain rfl : z = z₁ := Option.some.inj (H.before.symm.trans H₁.before)
      obtain ⟨u, hu, -⟩ := ring_sides H.exact H.valid hs
      have h5 : l < 1 + (runWord sd runs).length := by
        rcases (step_get H _ _).1 h1 with ⟨h5, -, -⟩ | ⟨l', -, h5⟩
        · have h6 := ring_length H.exact H.valid hs
          rw [hu] at h6
          simp only [List.length_map, List.length_finRange] at h6
          rw [h6]; exact h5
        · exact absurd (P2138.mem_sides.1 (List.mem_of_getElem? h5)) h3.2
      have h6 : l ≠ 0 := by
        rintro rfl
        unfold P2046.stepSides at h1
        simp only [List.append_assoc] at h1
        rw [List.getElem?_append_left (by omega)] at h1
        exact off H (List.mem_of_getElem? h1)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.2 h6)
      have h7 : l < (runWord sd runs).length := by omega
      obtain ⟨-, hsum, -⟩ := P1343.event_face H.valid hs
      obtain ⟨n', h8, h9⟩ := mate_exists hpos (hsum ▸ hpos) (s := sd) (runs := runs) ⟨l, h7⟩
      refine ⟨n', ?_⟩
      rw [hring]
      refine (mem_slots hw).2 ⟨l, ?_, h8, ?_, by rw [h2]; rfl⟩
      · rw [hs]; exact h7
      · rw [hs]; exact h9

end CriticalFK.P2048
#print axioms CriticalFK.P2048.ring_read
