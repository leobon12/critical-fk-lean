import CriticalFK.P874Split
import CriticalFK.P874Level
import CriticalFK.I01DefsMosaics

/-! P874: the darts and flags which belong to a piece. Sweep, jump, child and
survivor of one caller are disjoint. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

variable {x : PalmSample}

/-- Darts of the disks of a piece, and all flags inside of its cell. -/
def own (p : MosaicPiece x) : Set (TutteSide (ST1.representative x.2.1.1.1)) :=
  p.ownedDarts ∪ {d | ∃ t, d = .inl t ∧ flagRange x t ⊆ p.cell}

theorem centre_mem {t : ST1.Flag (ST4.size x.1)}
    {K : Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val)} (h : flagRange x t ⊆ K) :
    ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t centre ∈ K := h ⟨centre, rfl⟩

theorem Good.centre_iff {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (hD : Good D)
    {t : ST1.Flag n} (h : ST1.flagInclusion M.1.val t centre ∈ D.cell) : .inl t ∈ range D.dart := by
  rcases h with (h | h) | h
  · obtain ⟨u, hu, p, hp⟩ := mem_iUnion₂.mp h
    rw [← (centre_flag hp.symm).2]
    exact (hD.flags_iff u).1 hu
  · obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact (trace_centre ha).elim
  · have h1 := (centre_flag h.2).1
    have h2 : ∀ i : Fin 3, ∃ j, ST1.barycentric (ST1.triangleCorner i) j = 0 := by
      intro i
      fin_cases i
      · exact ⟨1, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
      · exact ⟨0, by simp [P489.bary_corner]⟩
    obtain ⟨j, hj⟩ := h2 (if D.blue then 0 else 2)
    rw [h1] at hj
    exact (centre_pos j hj).elim

theorem own_stop {b : S12.Address} {u : MosaicTime} {s : ℕ} {y}
    (hy : mosaicState x b s = some y) (hg : Good y.disk) :
    own (stopPiece x b u s) ⊆ range y.disk.dart := by
  rintro d (h | ⟨t, rfl, h⟩)
  · change d ∈ ((mosaicState x b s).map fun z => range z.disk.dart).getD ∅ at h
    rwa [hy] at h
  · rw [stop_cell hy] at h
    exact hg.centre_iff (centre_mem h)

/-- States of one caller: the disks decrease. -/
theorem states_anti {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hg : Good c.disk) :
    ∀ j i, i ≤ j → ∀ y w, mosaicState x b i = some y → mosaicState x b j = some w →
      Good w.disk ∧ range w.disk.dart ⊆ range y.disk.dart := by
  have good : ∀ i y, mosaicState x b i = some y → Good y.disk := fun i y h =>
    (prefix_cover hc hg .start i i le_rfl y h).1
  intro j
  induction j with
  | zero =>
    intro i hi y w hy hw
    obtain rfl : i = 0 := by omega
    obtain rfl := Option.some.inj (hy.symm.trans hw)
    exact ⟨good _ _ hy, Subset.rfl⟩
  | succ j ih =>
    intro i hi y w hy hw
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · obtain rfl := Option.some.inj (hy.symm.trans hw)
      exact ⟨good _ _ hy, Subset.rfl⟩
    · cases he : (mosaicTrace x b)[j]? with
      | none =>
        rw [requestState_eq hc] at hw
        simp [stateAt, he] at hw
      | some e =>
        rw [requestState_succ hc he] at hw
        cases hw
        obtain ⟨z, hz, hv⟩ := request_event hc he
        obtain ⟨g, h⟩ := ih i (by omega) y z hy hz
        exact ⟨(event_cover g hv).2.1, (event_split g hv).after.trans h⟩

theorem own_sweep {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hg : Good c.disk)
    {u : MosaicTime} {s : ℕ} {y} (hy : mosaicState x b s = some y) :
    own (sweepPiece x b u s) ⊆ range c.disk.dart \ range y.disk.dart := by
  have key : ∀ i e, i < s → (mosaicTrace x b)[i]? = some e → ∃ z, mosaicState x b i = some z ∧
      Good e.child ∧ Split z e.child e.after.disk (exposedOperation x.2.1 z e) ∧
      range z.disk.dart ⊆ range c.disk.dart ∧ range y.disk.dart ⊆ range e.after.disk.dart := by
    intro i e hi he
    obtain ⟨z, hz, hv⟩ := request_event hc he
    obtain ⟨g, h1⟩ := states_anti hc hg i 0 (Nat.zero_le _) _ z (requestState_zero hc) hz
    exact ⟨z, hz, (event_cover g hv).1, event_split g hv, h1,
      (states_anti hc hg s (i+1) hi _ y (requestState_succ hc he) hy).2⟩
  have hev : ∀ i e, (sweepPiece x b u s).events[i]? = some e →
      i < s ∧ (mosaicTrace x b)[i]? = some e := by
    intro i e h
    simp only [sweepPiece, List.drop_zero, Nat.sub_zero, List.getElem?_take] at h
    split_ifs at h with hi
    exact ⟨hi, h⟩
  have fin : ∀ {i e d}, i < s → (mosaicTrace x b)[i]? = some e → d ∈ range e.child.dart →
      d ∈ range c.disk.dart \ range y.disk.dart := by
    intro i e d hi he hd
    obtain ⟨z, -, -, hsp, h1, h2⟩ := key i e hi he
    exact ⟨h1 (hsp.child hd), fun h => Set.disjoint_left.mp hsp.disj hd (h2 h)⟩
  rintro d (⟨e, he, hd⟩ | ⟨t, rfl, h⟩)
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
    obtain ⟨h1, h2⟩ := hev i e hi
    exact fin h1 h2 hd
  · have h0 : _ ∈ ⋃ j : Fin (sweepPiece x b u s).events.length,
      (sweepPiece x b u s).events[j].child.cell ∪
        (((sweepPiece x b u s).eventBefore j).map
          (fun z => exposedOperation x.2.1 z (sweepPiece x b u s).events[j])).getD ∅ := centre_mem h
    obtain ⟨⟨i, hi⟩, h0⟩ := mem_iUnion.mp h0
    obtain ⟨h1, h2⟩ := hev i _ (List.getElem?_eq_getElem hi)
    obtain ⟨z, hz, g, hsp, h3, h4⟩ := key i _ h1 h2
    rcases h0 with h0 | h0
    · exact fin h1 h2 (g.centre_iff h0)
    · have hb : (sweepPiece x b u s).eventBefore i = some z := by
        unfold MosaicPiece.eventBefore
        split_ifs with h0
        · subst h0; exact hz
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
          have h5 : (sweepPiece x b u s).events[j]? = (mosaicTrace x b)[j]? := by
            simp only [sweepPiece, List.drop_zero, Nat.sub_zero, List.getElem?_take]
            exact if_pos (by omega)
          rw [requestState_eq hc] at hz
          rw [Nat.succ_sub_one, h5]
          simpa [stateAt] using hz
      simp only [hb, Option.map_some, Option.getD_some] at h0
      obtain ⟨h5, h6⟩ := hsp.ring t h0
      exact ⟨h3 h5, fun h => h6 (Or.inr (h4 h))⟩

theorem own_jump {b : S12.Address} {f : Bool} {ε : ℚ} {s : ℕ} {e y}
    (hy : mosaicState x b s = some y)
    (hsp : Split y e.child e.after.disk (exposedOperation x.2.1 y e)) :
    own (jumpPiece x b f ε s e) ⊆
      range y.disk.dart \ (range e.child.dart ∪ range e.after.disk.dart) := by
  rintro d (h | ⟨t, rfl, h⟩)
  · cases f
    · obtain ⟨⟨z, hz, hd⟩, hev⟩ := h
      obtain rfl := Option.some.inj (hy.symm.trans hz)
      have h1 := hev e (List.mem_singleton.2 rfl)
      exact ⟨hd, fun h => h.elim h1.1 h1.2⟩
    · exact h.elim
  · refine hsp.ring t ?_
    have h0 := centre_mem h
    cases f
    · change _ ∈ ((mosaicState x b s).map activeEdgeTrace).getD ∅ at h0
      rw [hy] at h0
      exact (edge_centre h0).elim
    · rw [jump_cell hy] at h0
      unfold exposedOperation
      unfold facePanel at h0 ⊢
      cases hs : e.step with
      | bridge a j =>
        simp only [hs] at h0
        obtain ⟨i, -⟩ := slice_flag h0
        exact i.elim0
      | face a r =>
        simp only [hs] at h0 ⊢
        exact Or.inl h0

/-- The pieces of one level are disjoint, and disjoint from the child. -/
theorem level_own {b : S12.Address} {c} (hc : mosaicCaller x b = some c) (hg : Good c.disk)
    (u v : MosaicTime) {P : ℝ} {ε : ℚ} {f : Bool} {r s : ℕ} {e}
    (h : mosaicJump x b P ε f r = some (s, e)) :
    let A := own (sweepPiece x b u s)
    let J := own (jumpPiece x b f ε s e)
    let T := own (stopPiece x b v (s+1))
    let K := range e.child.dart
    let R := range c.disk.dart
    (A ⊆ R ∧ J ⊆ R ∧ T ⊆ R ∧ K ⊆ R) ∧ (Disjoint A J ∧ Disjoint A T ∧ Disjoint A K) ∧
      (Disjoint J T ∧ Disjoint J K) ∧ Disjoint T K ∧ 0 < e.after.disk.filling.1 ∧
      (0 < c.disk.filling.1) ∧ ∃ w ∈ c.disk.boundary, ∀ d ∈ K, sideNumber d ≠ w := by
  obtain ⟨-, he, -⟩ := requestJump_spec h
  obtain ⟨y, hy, hv⟩ := request_event hc he
  obtain ⟨g, h1⟩ := states_anti hc hg s 0 (Nat.zero_le _) _ y (requestState_zero hc) hy
  have hsp := event_split g hv
  have a1 := own_sweep (u := u) hc hg hy
  have a2 := own_jump (f := f) (ε := ε) (b := b) hy hsp
  have a3 := own_stop (u := v) (requestState_succ hc he) (event_cover g hv).2.1
  dsimp only [start] at h1
  refine ⟨⟨fun d h => (a1 h).1, fun d h => h1 (a2 h).1, fun d h => h1 (hsp.after (a3 h)),
    hsp.child.trans h1⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, valid_pos hv.2.1, ?_⟩
  · exact Set.disjoint_left.mpr fun d h h' => (a1 h).2 (a2 h').1
  · exact Set.disjoint_left.mpr fun d h h' => (a1 h).2 (hsp.after (a3 h'))
  · exact Set.disjoint_left.mpr fun d h h' => (a1 h).2 (hsp.child h')
  · exact Set.disjoint_left.mpr fun d h h' => (a2 h).2 (Or.inr (a3 h'))
  · exact Set.disjoint_left.mpr fun d h h' => (a2 h).2 (Or.inl h')
  · exact Set.disjoint_left.mpr fun d h h' => Set.disjoint_left.mp hsp.disj h' (a3 h)
  · -- the first event of the caller frees its active slot
    have h0 : 0 < (mosaicTrace x b).length := by
      have := (List.getElem?_eq_some_iff.mp he).1; omega
    obtain ⟨e₀, he₀⟩ : ∃ e₀, (mosaicTrace x b)[0]? = some e₀ := ⟨_, List.getElem?_eq_getElem h0⟩
    obtain ⟨z, hz, hv₀⟩ := request_event hc he₀
    have hz' := requestState_zero hc
    obtain rfl := Option.some.inj (hz.symm.trans hz')
    have hs0 := event_split (z := start x c) hg hv₀
    refine ⟨valid_pos hv₀.1, _, active_boundary hv₀.1, fun d hd => hs0.slot d ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · obtain rfl := Option.some.inj (he.symm.trans he₀)
      exact Or.inl hd
    · exact Or.inr ((states_anti hc hg s 1 hs _ y (requestState_succ hc he₀) hy).2 (hsp.child hd))

end CriticalFK.P874
