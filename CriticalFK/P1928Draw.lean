import CriticalFK.P1488Plan
import CriticalFK.P1930Draw
import CriticalFK.P1492Cut
import CriticalFK.P580Arc

noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1928
open I01 S03 ST1 P490 P506 P579 P1487 P1492

variable {n : ℕ+} {M : ST1.Decorated n}

/-- One step, slot by slot (`P587.stepSlot`). -/
theorem step_draw {T C E : EmbeddedDisk M} {g : F14.Step} (hT : DiskGeometry T) (h : EmbeddedStep T g C E) :
    range C.dart ⊆ range T.dart ∧ range E.dart ⊆ range T.dart ∧ E.blue = T.blue ∧ E.filling.1 = g.next T.filling.1 ∧
    ∀ s, 0 < s → s < T.filling.1 →
      (∀ i, (P587.stepSlot T.filling.1 s g).1 = some i → sd C i = sd T s ∧ C.blue = T.blue) ∧
      ((P587.stepSlot T.filling.1 s g).1 = none → (P587.stepSlot T.filling.1 s g).2 ≠ 0 →
        (P587.stepSlot T.filling.1 s g).2 < E.filling.1 ∧ sd E (P587.stepSlot T.filling.1 s g).2 = sd T s) := by
  rcases g with ⟨_ | _, j⟩ | ⟨side, runs⟩
  · obtain ⟨rfl, h⟩ := h
    obtain ⟨rt, hb⟩ := bridge_at hT h
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    have hp := hb.per
    refine ⟨hb.subD, hb.subE, b2, by simp only [F14.Step.next]; omega, fun s h0 hs => ⟨fun i hi => ?_, fun h1 h2 => ?_⟩⟩
    · simp only [P587.stepSlot] at hi
      split_ifs at hi with h3
      obtain rfl := Option.some.inj hi
      refine ⟨?_, b1⟩
      rw [← hb.left _ h3]; congr 1; omega
    · simp only [P587.stepSlot] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ with h3
      refine ⟨by omega, ?_⟩
      rw [← hb.right _ (by omega)]; congr 1; omega
  · obtain ⟨rfl, D, hr, h⟩ := h
    obtain ⟨rt, hb⟩ := bridge_at hT h
    obtain ⟨-, -, -, -, b1, b2, -⟩ := h
    obtain ⟨r1, r2, r3, r4⟩ := reroot_sd hr
    have hp := hb.per
    refine ⟨hb.subE, r1 ▸ hb.subD, r3.trans b1, by simp only [F14.Step.next]; omega, fun s h0 hs => ⟨fun i hi => ?_, fun h1 h2 => ?_⟩⟩
    · simp only [P587.stepSlot] at hi
      split_ifs at hi with h3
      obtain rfl := Option.some.inj hi
      refine ⟨?_, b2⟩
      rw [← hb.right _ (by omega)]; congr 1; omega
    · obtain ⟨h3, h4⟩ := P587.right_fact h1 h2
      rw [h4] at h2 ⊢
      have h5 : T.filling.1 - (C.filling.1 + 2) = E.filling.1 := by omega
      rw [h5] at h2 ⊢
      have h6 : s < E.filling.1 := by
        rcases (show s ≤ E.filling.1 by omega).lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [h, Nat.mod_self]) h2
      rw [Nat.mod_eq_of_lt h6]
      refine ⟨h6, ?_⟩
      rw [r4 s h6, show s + (E.filling.1 - 1) = (s - 1) + D.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
        ← hb.left _ (by omega)]
      congr 1; omega
  · obtain ⟨D, hr, h⟩ := h
    obtain ⟨rt, lk, hb⟩ := face_at hT h
    obtain ⟨-, -, -, -, -, -, -, -, b2, -⟩ := h
    obtain ⟨r1, r2, r3, r4⟩ := reroot_sd hr
    have hp := hb.per
    have hk := hb.one
    have hn : E.filling.1 = T.filling.1 + runs.length - 2 := by omega
    refine ⟨hb.subC, r1 ▸ hb.subE, r3.trans b2, by cases side <;> simp only [F14.Step.next] <;> omega,
      fun s h0 hs => ⟨fun i hi => by cases side <;> simp [P587.stepSlot] at hi, fun h1 h2 => ?_⟩⟩
    have key : sd T s = sd D (s + runs.length - 2) := by
      have := hb.outer (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at this
      rw [this]; congr 1; omega
    cases side
    · simp only [P587.stepSlot] at h2 ⊢
      refine ⟨by omega, ?_⟩
      rw [r4 _ (by omega), key]
      simp only [ringRoot, ite_true, Nat.add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [P587.stepSlot] at h2 ⊢
      rw [← hn] at h2 ⊢
      have h6 : s < E.filling.1 := by
        rcases (show s ≤ E.filling.1 by omega).lt_or_eq with h | h
        · exact h
        · exact absurd (by rw [h, Nat.mod_self]) h2
      rw [Nat.mod_eq_of_lt h6]
      refine ⟨h6, ?_⟩
      rw [r4 s h6, key]
      congr 1
      simp only [ringRoot, reduceCtorEq, ite_false]
      rw [← r2, Nat.add_mod_mod, show s + (runs.length + E.filling.1 - 2) = (s + runs.length - 2) + E.filling.1 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Every child of a run is drawn, and `slotDestination` says which side of the map a slot is. -/
theorem run_draw (l : List (F14.Step × S08.Filling)) : ∀ (T : EmbeddedDisk M) (S : S08.Filling),
    DiskGeometry T → Runs T.filling l S → ∃ K : ℕ → EmbeddedDisk M,
      (∀ v ≤ l.length, DiskGeometry (K v) ∧ (K v).filling = (l[v]?.map Prod.snd).getD S ∧
        range (K v).dart ⊆ range T.dart ∧ (K v).cell ⊆ T.cell) ∧
      ∀ s < T.filling.1, ∀ z, slotDestination T.filling.1 s (l.map Prod.fst) = some z →
        z.1 ≤ l.length ∧ sd (K z.1) z.2 = sd T s ∧ (K z.1).blue = T.blue := by
  induction l with
  | nil =>
    intro T S hT hR
    cases hR with
    | nil _ _ h hr =>
      refine ⟨fun _ => T, fun v _ => ⟨hT, by simpa using P1930.nil_eq h hr, subset_rfl, subset_rfl⟩, fun s _ z hz => ?_⟩
      rcases s with _ | s
      · simp [P587.dest_zero] at hz
      · simp only [List.map_nil, slotDestination, Option.some.injEq] at hz
        subst hz
        exact ⟨le_rfl, rfl, rfl⟩
  | cons x l ih =>
    intro T S hT hR
    cases hR with
    | cons _ C' E' _ g _ hs hr =>
      obtain ⟨C, E, rfl, he⟩ := step_exists hT hs
      obtain rfl := splits_unique hs (step_splits hT he)
      have hc := (step_facts hT he).1
      obtain ⟨d1, d2, d3, d4, d5⟩ := step_draw hT he
      obtain ⟨K, k1, k2⟩ := ih E S hc.gE hr
      refine ⟨fun v => v.casesOn C K, fun v hv => ?_, fun s hs' z hz => ?_⟩
      · cases v with
        | zero => exact ⟨hc.gC, rfl, d1, hc.subC⟩
        | succ v =>
          obtain ⟨a1, a2, a3, a4⟩ := k1 v (by simpa using hv)
          exact ⟨a1, by simpa using a2, a3.trans d2, a4.trans hc.subE⟩
      · rcases Nat.eq_zero_or_pos s with rfl | h0
        · simp [P587.dest_zero] at hz
        obtain ⟨f1, f2⟩ := d5 s h0 hs'
        rw [List.map_cons, P587.dest_cons h0] at hz
        cases h1 : (P587.stepSlot T.filling.1 s g).1 with
        | some i =>
          rw [h1] at hz
          obtain rfl := Option.some.inj hz
          exact ⟨Nat.zero_le _, f1 i h1⟩
        | none =>
          rw [h1] at hz
          obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hz
          have h2 : (P587.stepSlot T.filling.1 s g).2 ≠ 0 := fun h => by simp [h, P587.dest_zero] at hw
          obtain ⟨f3, f4⟩ := f2 h1 h2
          rw [← d4] at hw
          obtain ⟨g1, g2, g3⟩ := k2 _ f3 w hw
          exact ⟨by simpa using g1, g2.trans f4, g3.trans d3⟩

structure At (U : EmbeddedDisk M) (P : PolygonState) (key : List ℕ) (F : S08.Filling) (K : EmbeddedDisk M) : Prop where
  geo : DiskGeometry K
  filling : K.filling = F
  darts : range K.dart ⊆ range U.dart
  cell : K.cell ⊆ U.cell
  slot : ∀ y x, P.place y = some (key, x) → sd K x = sd U y ∧ K.blue = U.blue

def Inv (U : EmbeddedDisk M) (P : PolygonState) : Prop :=
  ∀ key F, P.polygon key = some F → ∃ K, At U P key F K

theorem inv_initial {U : EmbeddedDisk M} (hU : DiskGeometry U) : Inv U (initialPolygons U.filling) := by
  intro key F h
  simp only [initialPolygons] at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  refine ⟨U, hU, rfl, subset_rfl, subset_rfl, fun y x hx => ?_⟩
  simp only [initialPolygons] at hx
  split_ifs at hx
  simp only [Option.some.injEq, Prod.mk.injEq] at hx
  exact ⟨by rw [hx.2], rfl⟩

theorem segment_runs {F : S08.Filling} {i : ℕ} {coins : List Bool} {S : SegmentTrace} (h : segmentFrom F i coins = some S) :
    F.1 ≠ 0 ∧ ∃ E, reroot F.2 i = some E ∧ Runs ⟨F.1, E⟩ S.steps S.survivor ∧ S.perimeter = F.1 := by
  have hp := (P587.segment_facts h).1
  unfold segmentFrom at h
  split_ifs at h with h0
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.1 h
  have hc := P503.DiskEncoding_of.1 F.1 E fun k => coins[k]?.getD false
  exact ⟨h0, E, hE, GapDrawing_of.2 _ _ hc.1 hc.2.1, hp⟩

/-- The starting polygon of a run, read from its first slot. -/
theorem run_poly {U : EmbeddedDisk M} {P : PolygonState} (hI : Inv U P) {seed : Option ℕ} {c : List Bool} {r : HelperRun}
    (hr : P.run seed c = some r) : ∃ K T : EmbeddedDisk M, At U P r.key r.filling K ∧ EmbeddedReroot K T r.slot ∧
      DiskGeometry T ∧ Runs T.filling r.trace.steps r.trace.survivor ∧ r.trace.perimeter = T.filling.1 ∧
      K.filling.1 ≠ 0 ∧ T.flags = K.flags ∧ T.cell = K.cell := by
  obtain ⟨h1, h2⟩ := P574.run_some hr
  obtain ⟨K, hK⟩ := hI _ _ h1
  rw [← hK.filling] at h2
  obtain ⟨h0, E, hE, hR, hp⟩ := segment_runs h2
  obtain ⟨T, hT, hf⟩ := P1930.reroot_exists hK.geo hE
  obtain ⟨s1, s2⟩ := P1930.reroot_same hK.geo hT h0
  exact ⟨K, T, hK, hT, (P1284.reroot_inheritance n M K T _ hT hK.geo).1, hf ▸ hR, by rw [hp, hT.1], h0, s1, s2⟩

theorem inv_after {U : EmbeddedDisk M} {k : ℕ} {P : PolygonState} (hG : P587.Good k P) (hI : Inv U P) {seed : Option ℕ}
    {c : List Bool} {r : HelperRun} (hr : P.run seed c = some r) : Inv U (P.after k r) := by
  have hplace : ∀ y q x, (P.after k r).place y = some (q, x) → (P.place y = some (q, x) ∧ q ≠ r.key) ∨
      ∃ a w, P.place y = some (r.key, a) ∧ q = r.key ++ [k, w] ∧
        slotDestination r.filling.1 ((a + r.filling.1 - r.slot) % r.filling.1) (r.trace.steps.map Prod.fst) = some (w, x) := by
    intro y q x h
    simp only [PolygonState.after, Option.bind_eq_some_iff] at h
    obtain ⟨⟨q0, a⟩, h1, h2⟩ := h
    dsimp only at h2
    split_ifs at h2 with hk
    · obtain ⟨⟨w, x'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 h2
      simp only [Prod.mk.injEq] at h4
      obtain ⟨rfl, rfl⟩ := h4
      exact .inr ⟨a, w, hk ▸ h1, rfl, h3⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact .inl ⟨h1, hk⟩
  obtain ⟨K, T, hK, hT, gT, hR, -, h0, -, hcell⟩ := run_poly hI hr
  obtain ⟨C, c1, c2⟩ := run_draw _ T _ gT hR
  obtain ⟨r1, r2, r3, r4⟩ := reroot_sd hT
  have hslot : r.slot < r.filling.1 := by
    obtain ⟨y₀, -, hy₀⟩ := P587.run_from hr
    obtain ⟨F, f1, f2⟩ := hG.bound _ _ hy₀
    dsimp only at f1 f2
    rw [(P574.run_some hr).1] at f1
    rw [Option.some.inj f1]; exact f2
  have hper : T.filling.1 = r.filling.1 := by rw [r2, hK.filling]
  have hdest : ∀ {y a w x}, P.place y = some (r.key, a) →
      slotDestination r.filling.1 ((a + r.filling.1 - r.slot) % r.filling.1) (r.trace.steps.map Prod.fst) = some (w, x) →
      w ≤ r.trace.steps.length ∧ sd (C w) x = sd U y ∧ (C w).blue = U.blue := by
    intro y a w x h1 h2
    have hlt : (a + r.filling.1 - r.slot) % r.filling.1 < T.filling.1 := by rw [hper]; exact Nat.mod_lt _ (by omega)
    have ha : a < r.filling.1 := by
      obtain ⟨F, f1, f2⟩ := hG.bound _ _ h1
      dsimp only at f1 f2
      rw [(P574.run_some hr).1] at f1
      rw [Option.some.inj f1]; exact f2
    obtain ⟨d1, d2, d3⟩ := c2 _ hlt (w, x) (by rw [hper]; exact h2)
    obtain ⟨e1, e2⟩ := hK.slot _ _ h1
    refine ⟨d1, d2.trans ?_, d3.trans (r3.trans e2)⟩
    rw [r4 _ hlt, ← e1, hK.filling]
    congr 1
    rw [Nat.mod_add_mod, show a + r.filling.1 - r.slot + r.slot = a + r.filling.1 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  intro q F hF
  simp only [PolygonState.after] at hF
  split_ifs at hF with hk hex
  · obtain rfl := Option.some.inj hF
    obtain ⟨hv, hq⟩ := hex.choose_spec
    generalize hex.choose = v at hv hq ⊢
    subst hq
    obtain ⟨a1, a2, a3, a4⟩ := c1 v hv
    refine ⟨C v, a1, a2, (a3.trans r1.subset).trans hK.darts, (a4.trans hcell.subset).trans hK.cell, fun y x h => ?_⟩
    rcases hplace _ _ _ h with ⟨h1, -⟩ | ⟨a, w, h1, h2, h3⟩
    · exact absurd (hG.name _ _ h1 _ _ _ rfl) (lt_irrefl _)
    · obtain rfl : v = w := by simpa using h2
      exact (hdest h1 h3).2
  · obtain ⟨L, hL⟩ := hI _ _ hF
    refine ⟨L, hL.geo, hL.filling, hL.darts, hL.cell, fun y x h => ?_⟩
    rcases hplace _ _ _ h with ⟨h1, -⟩ | ⟨a, w, h1, h2, h3⟩
    · exact hL.slot _ _ h1
    · exact absurd ⟨w, (hdest h1 h3).1, h2⟩ hex

theorem inv_before {U : EmbeddedDisk M} (hU : DiskGeometry U) (seed : ℕ → Option ℕ) (c : ℕ → List Bool) (k : ℕ) :
    Inv U (polygonsBefore U.filling seed c k) := by
  induction k with
  | zero => exact inv_initial hU
  | succ k ih =>
    simp only [polygonsBefore]
    cases hr : (polygonsBefore U.filling seed c k).run (seed k) (c k) with
    | none => exact ih
    | some r => exact inv_after (P587.good_before _ _ _ _) ih hr

end CriticalFK.P1928
