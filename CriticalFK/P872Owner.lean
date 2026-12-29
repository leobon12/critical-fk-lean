import CriticalFK.P872Geometry

/-! P872: what the pieces of one caller read, own and cover, in terms of step numbers. -/
noncomputable section
open Set
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 S03 P873

variable {x : PalmSample} {n : S12.Address} {c : FanCaller (ST1.representative x.2.1.1.1)}

/-- The steps of a list of consecutive events. -/
theorem sweep_read (hc : mosaicCaller x n = some c) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (t v : MosaicTime) (k : Fin (readMosaicPiece x P q m i (.sweep n t v)).events.length) :
    let p := readMosaicPiece x P q m i (.sweep n t v)
    p.first + k < p.last ∧ (mosaicTrace x n)[p.first + k]? = some p.events[k] ∧
      p.eventBefore k = mosaicState x n (p.first + k) := by
  intro p
  have hE : ∀ j, p.events[j]? = if j < p.last - p.first then (mosaicTrace x n)[p.first + j]?
      else none := by
    intro j
    change (((mosaicTrace x n).drop p.first).take (p.last - p.first))[j]? = _
    rw [List.getElem?_take, List.getElem?_drop]
  have hk := hE k
  rw [List.getElem?_eq_getElem k.2] at hk
  split_ifs at hk with h
  refine ⟨by omega, hk.symm, ?_⟩
  unfold MosaicPiece.eventBefore
  split_ifs with h0
  · rw [h0, Nat.add_zero]; rfl
  · rw [hE, if_pos (by omega), P874.requestState_eq hc, P874.stateAt, if_neg (by omega)]
    congr 2
    omega

theorem sweep_cell (hc : mosaicCaller x n = some c) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (t v : MosaicTime) {y} (hy : y ∈ (readMosaicPiece x P q m i (.sweep n t v)).cell) :
    ∃ l e z, (readMosaicPiece x P q m i (.sweep n t v)).first ≤ l ∧
      l < (readMosaicPiece x P q m i (.sweep n t v)).last ∧ (mosaicTrace x n)[l]? = some e ∧
      mosaicState x n l = some z ∧ y ∈ e.child.cell ∪ exposedOperation x.2.1 z e := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp (show y ∈ ⋃ k, _ from hy)
  obtain ⟨h1, h2, h3⟩ := sweep_read hc P q m i t v k
  obtain ⟨z, hz, -⟩ := P874.request_event hc h2
  refine ⟨_, _, z, Nat.le_add_right _ _, h1, h2, hz, ?_⟩
  rw [h3, hz] at hk
  exact hk

theorem sweep_covers (hc : mosaicCaller x n = some c) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (t v : MosaicTime) {l : ℕ} {e z}
    (h1 : (readMosaicPiece x P q m i (.sweep n t v)).first ≤ l)
    (h2 : l < (readMosaicPiece x P q m i (.sweep n t v)).last)
    (he : (mosaicTrace x n)[l]? = some e) (hz : mosaicState x n l = some z) :
    e.child.cell ∪ exposedOperation x.2.1 z e ⊆ (readMosaicPiece x P q m i (.sweep n t v)).cell := by
  set p := readMosaicPiece x P q m i (.sweep n t v) with hp
  have hE : p.events[l - p.first]? = some e := by
    change (((mosaicTrace x n).drop p.first).take (p.last - p.first))[l - p.first]? = _
    rw [List.getElem?_take, List.getElem?_drop, if_pos (by omega), Nat.add_sub_cancel' h1, he]
  obtain ⟨hk, hk'⟩ := List.getElem?_eq_some_iff.mp hE
  obtain ⟨-, -, h3⟩ := sweep_read hc P q m i t v ⟨_, hk⟩
  intro y hy
  refine mem_iUnion.mpr ⟨⟨_, hk⟩, ?_⟩
  change y ∈ p.events[l - p.first].child.cell ∪ ((p.eventBefore (l - p.first)).map
    (fun z => exposedOperation x.2.1 z p.events[l - p.first])).getD ∅
  have h3' : p.eventBefore (l - p.first) = some z := by
    rw [show p.eventBefore (l - p.first) = _ from h3]
    change mosaicState x n (p.first + (l - p.first)) = _
    rw [Nat.add_sub_cancel' h1, hz]
  rw [h3', hk']
  exact hy

/-- A valid jump piece shows one step of the right kind and a part of what it exposes. -/
theorem jump_read (hc : mosaicCaller x n = some c) {P : ℝ} {q Q : MosaicRequests} {m : MosaicMarks}
    {i : ℕ} {r : MosaicRequest} (hr : r.isJump = true) (ha : r.address = n)
    (hv : (readMosaicPiece x P q m i r).Valid P Q m) :
    ∃ e z, let p := readMosaicPiece x P q m i r
      (mosaicTrace x n)[p.first]? = some e ∧ mosaicState x n p.first = some z ∧
      p.last = p.first + 1 ∧
      (∀ d ∈ p.ownedDarts, (∃ ε, r = .bridge n ε) ∧ (∃ s j, e.step = .bridge s j) ∧
        d ∈ range z.disk.dart ∧ d ∉ range e.child.dart ∧ d ∉ range e.after.disk.dart) ∧
      ((∃ s j, e.step = .bridge s j) ∧ p.cell = activeEdgeTrace z ∨
        ∃ s runs, e.step = .face s runs ∧
          (p.cell = (facePanel x.2.1 z e).slice p.outerStart p.outerStop ∨
            p.outerStart = 0 ∧ p.outerStop = runs.length ∧
              p.cell = (facePanel x.2.1 z e).slice 0 (facePanel x.2.1 z e).outer)) := by
  have hjump : ∀ ε f k j e, mosaicJump x n P ε f k = some (j, e) →
      (mosaicTrace x n)[j]? = some e ∧
      ((∃ s i, e.step = .bridge s i) ∧ f = false ∨ (∃ s runs, e.step = .face s runs) ∧ f = true) := by
    intro ε f k j e h
    obtain ⟨j', h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e', h2, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    refine ⟨h2, ?_⟩
    have h3 := (List.mem_filter.mp (List.mem_of_getElem? h1)).2
    rw [h2] at h3
    cases hs : e.step <;> cases f <;> simp_all
  cases r with
  | bridge a ε =>
    obtain rfl : a = n := ha
    cases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := hjump _ _ _ _ _ hj
      obtain ⟨z, hz, -⟩ := P874.request_event hc h1
      have hb : ∃ s i, e.step = .bridge s i := by simpa using h2
      refine ⟨e, z, ?_⟩
      simp only [readMosaicPiece, MosaicRequest.address, hj, hz, h1, MosaicPiece.ownedDarts,
        MosaicPiece.cell, Option.map_some, Option.getD_some, true_and]
      refine ⟨?_, Or.inl ⟨hb, trivial⟩⟩
      rintro d ⟨⟨z', hz', hd⟩, hn⟩
      cases Option.some.inj hz'
      exact ⟨⟨ε, rfl⟩, hb, hd, hn e (List.mem_singleton.mpr rfl)⟩
  | face a ε =>
    obtain rfl : a = n := ha
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := hjump _ _ _ _ _ hj
      obtain ⟨z, hz, -⟩ := P874.request_event hc h1
      obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa using h2
      refine ⟨e, z, ?_⟩
      simp only [readMosaicPiece, MosaicRequest.address, hj, hz, h1, MosaicPiece.ownedDarts,
        MosaicPiece.cell, MosaicPiece.panel, List.head?_cons, hs, true_and]
      exact ⟨fun d hd => hd.elim, Or.inr ⟨s, runs, rfl, Or.inr ⟨rfl, trivial⟩⟩⟩
  | chunk a ε t v =>
    obtain rfl : a = n := ha
    cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
    | none => simp [readMosaicPiece, MosaicRequest.address, hj, MosaicPiece.Valid] at hv
    | some je =>
      obtain ⟨j, e⟩ := je
      obtain ⟨h1, h2⟩ := hjump _ _ _ _ _ hj
      obtain ⟨z, hz, -⟩ := P874.request_event hc h1
      obtain ⟨s, runs, hs⟩ : ∃ s runs, e.step = .face s runs := by simpa using h2
      refine ⟨e, z, ?_⟩
      simp only [readMosaicPiece, MosaicRequest.address, hj, hz, h1, MosaicPiece.ownedDarts,
        MosaicPiece.cell, MosaicPiece.panel, List.head?_cons, hs, true_and]
      exact ⟨fun d hd => hd.elim, Or.inr ⟨s, runs, rfl, Or.inl trivial⟩⟩
  | _ => cases hr

/-- Darts of the steps `lo ≤ l < hi`. -/
def Between (x : PalmSample) (n : S12.Address) (lo hi : ℕ) : Darts x :=
  {d | ∃ l, lo ≤ l ∧ l < hi ∧ d ∈ At x n l}

theorem stuff_cases {p : MosaicPiece x} {d} (h : d ∈ stuff p) : d ∈ p.ownedDarts ∨
    ∃ t, d = .inl t ∧ ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t P874.centre ∈ p.cell := by
  rcases h with h | ⟨t, ht, rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, rfl, ht ⟨P874.centre, rfl⟩⟩

theorem sweep_own (hc : mosaicCaller x n = some c) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (t v : MosaicTime) : stuff (readMosaicPiece x P q m i (.sweep n t v)) ⊆
      Between x n (readMosaicPiece x P q m i (.sweep n t v)).first
        (readMosaicPiece x P q m i (.sweep n t v)).last := by
  intro d hd
  rcases stuff_cases hd with hd | ⟨t', rfl, ht⟩
  · obtain ⟨e, he, hd⟩ : ∃ e ∈ (readMosaicPiece x P q m i (.sweep n t v)).events,
        d ∈ range e.child.dart := hd
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    obtain ⟨h1, h2, -⟩ := sweep_read hc P q m i t v ⟨k, hk⟩
    exact ⟨_, Nat.le_add_right _ _, h1, child_at hc h2 hd⟩
  · obtain ⟨l, e, z, h1, h2, he, hz, hy⟩ := sweep_cell hc P q m i t v ht
    refine ⟨l, h1, h2, ?_⟩
    rcases hy with hy | hy
    · obtain ⟨z', -, hv, hx, -, -⟩ := step_data hc he
      exact child_at hc he ((exact_event hx hv).1.good.centre_iff hy)
    · exact (exposed_at hc he hz hy).1

theorem jump_own (hc : mosaicCaller x n = some c) {P : ℝ} {q Q : MosaicRequests} {m : MosaicMarks}
    {i : ℕ} {r : MosaicRequest} (hr : r.isJump = true) (ha : r.address = n)
    (hv : (readMosaicPiece x P q m i r).Valid P Q m) {e}
    (he : (mosaicTrace x n)[(readMosaicPiece x P q m i r).first]? = some e) :
    stuff (readMosaicPiece x P q m i r) ⊆
      At x n (readMosaicPiece x P q m i r).first \ range e.child.dart := by
  obtain ⟨e', z, he', hz, -, h0, h⟩ := jump_read hc hr ha hv
  cases he.symm.trans he'
  intro d hd
  rcases stuff_cases hd with hd | ⟨t, rfl, ht⟩
  · obtain ⟨-, -, h1, h2, h3⟩ := h0 d hd
    exact ⟨⟨z, e, hz, he, h1, h3⟩, h2⟩
  · refine exposed_at hc he hz ?_
    rcases h with ⟨⟨s, j, hs⟩, h⟩ | ⟨s, runs, hs, h⟩
    · rw [h] at ht
      exact (P874.edge_centre ht).elim
    · unfold exposedOperation
      rw [hs]
      left
      obtain ⟨z', hz', hv', hx, -, -⟩ := step_data hc he
      cases hz.symm.trans hz'
      have hcov := event_cover hx hv'
      rw [hs] at hcov
      rcases h with h | ⟨-, -, h⟩ <;> rw [h] at ht
      · obtain ⟨t1, ⟨k, -, a2, u, hu, htu⟩, hq⟩ := mem_iUnion₂.mp ht
        refine mem_iUnion₂.mpr ⟨t1, ⟨k, Nat.zero_le _, ?_, u, hu, htu⟩, hq⟩
        exact panel_bound hs k
      · exact ht

theorem stop_own (hc : mosaicCaller x n = some c) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks)
    (i : ℕ) (t : MosaicTime) : stuff (readMosaicPiece x P q m i (.terminal n t)) ⊆
      St x n (readMosaicPiece x P q m i (.terminal n t)).first := by
  intro d hd
  set l := (readMosaicPiece x P q m i (.terminal n t)).first with hl
  cases hz : mosaicState x n l with
  | none =>
    rcases stuff_cases hd with hd | ⟨t', rfl, ht⟩
    · change d ∈ ((mosaicState x n l).map fun z => range z.disk.dart).getD ∅ at hd
      rw [hz] at hd; exact hd.elim
    · change _ ∈ ((mosaicState x n l).map (·.disk.cell)).getD ∅ at ht
      rw [hz] at ht; exact ht.elim
  | some z =>
    refine ⟨z, hz, ?_⟩
    rcases stuff_cases hd with hd | ⟨t', rfl, ht⟩
    · change d ∈ ((mosaicState x n l).map fun z => range z.disk.dart).getD ∅ at hd
      rwa [hz] at hd
    · change _ ∈ ((mosaicState x n l).map (·.disk.cell)).getD ∅ at ht
      rw [hz] at ht
      exact (state_anti hc (Nat.zero_le l) (P874.requestState_zero hc) hz).1.good.centre_iff ht

theorem between_disj (hc : mosaicCaller x n = some c) {a b a' b' : ℕ} (h : b ≤ a' ∨ b' ≤ a) :
    Disjoint (Between x n a b) (Between x n a' b') := by
  refine Set.disjoint_left.mpr ?_
  rintro d ⟨l, h1, h2, hd⟩ ⟨l', h1', h2', hd'⟩
  exact Set.disjoint_left.mp (at_disj hc (show l ≠ l' by omega)) hd hd'

end CriticalFK.P872
