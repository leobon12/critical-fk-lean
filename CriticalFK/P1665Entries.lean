import CriticalFK.P1665Kids
import CriticalFK.P967Cut

/-! P1665: every entry of a chart is found at finitely many addresses of the primary tree. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1665
open S08 I01 P1153 P1311 P1291

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- What is used of one sample with its marks. -/
structure Nice (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) : Prop where
  good : P1311.Good p ω
  dense : Dense p ω
  neutral : Neutral p ω m
  ends : Ends p ω m
  bit : ∀ j, (p.finite j ω).2.2.2 = false

theorem finite_union {ι : Type*} [Finite ι] {Q : ι → Finset S12.Address → ℕ → Prop}
    (mono : ∀ r F F' j, F ⊆ F' → Q r F j → Q r F' j) (h : ∀ r, ∃ F, ∀ᶠ j in atTop, Q r F j) :
    ∃ F, ∀ᶠ j in atTop, ∀ r, Q r F j := by
  have := Fintype.ofFinite ι
  choose F hF using h
  exact ⟨Finset.univ.biUnion F, (eventually_all.2 hF).mono fun j hj r =>
    mono r _ _ j (Finset.subset_biUnion_of_mem F (Finset.mem_univ r)) (hj r)⟩

theorem piece_get {x : PalmSample} {P : ℝ} {h i : ℕ} {r} (hr : (mosaicRequests h)[i]? = some r) :
    (finiteMosaicPieces x P h m)[i]? = some (readMosaicPiece x P (mosaicRequests h) m i r) := by
  simp [finiteMosaicPieces, List.getElem?_zipIdx, hr]

theorem piece_none {x : PalmSample} {P : ℝ} {h i : ℕ} (hr : (mosaicRequests h)[i]? = none) :
    (finiteMosaicPieces x P h m)[i]? = none := by
  simp only [finiteMosaicPieces, List.getElem?_map, List.getElem?_zipIdx, hr, Option.map_none]

/-- An entry which is no stopped terminal starts at step 0. -/
theorem zero_of {x : PalmSample} {P : ℝ} {o : Option (Fin c.blocks)} {i l : ℕ} {n t} {a : S12.Address}
    (hr : (mosaicRequests c.key.requests)[l]? = some (.terminal n t))
    (he : cutEntry c x P m o i = terminalEntry x (readMosaicPiece x P (mosaicRequests c.key.requests) m l (.terminal n t)))
    (hs : a ≠ [] ∨ ¬ P967.Stopped c x P m o i) :
    a ≠ [] ∨ requestStep x P (mosaicRequests c.key.requests) m n t = 0 := by
  refine hs.imp id fun hs => ?_
  by_contra h0
  exact hs ⟨_, piece_mem hr, ⟨n, t, rfl⟩, h0, he⟩

/-- **Entries of a block.** -/
theorem block_reach (H : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (b : Fin c.blocks) (i : ℕ) (a : S12.Address) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j ω) (p.scale j) m (some b) i = some d →
      (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m (some b) i) → Reach F (p.finite j ω) (p.scale j) a d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) H.good H.dense H.neutral hl i
  obtain ⟨F₁, ht⟩ := finite_union (ι := Fin (compiledLayout c b).terminals.length) (Q := fun r F j => ∀ q d,
      (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[(compiledLayout c b).terminals[r]]? = some q →
      terminalEntry (p.finite j ω) q = some d →
      cutEntry c (p.finite j ω) (p.scale j) m (some b) i = terminalEntry (p.finite j ω) q →
      (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m (some b) i) → Reach F (p.finite j ω) (p.scale j) a d)
    (fun r F F' j h h1 q d h2 h3 h4 h5 => (h1 q d h2 h3 h4 h5).mono h) fun r => by
    obtain ⟨j₀, h0⟩ := hr.exists
    obtain ⟨-, h1⟩ := P1118.terminal_group h0 (P1118.layout_terminal (List.getElem_mem r.isLt))
    obtain ⟨n, t, h2⟩ : ∃ n t, (mosaicRequests c.key.requests)[(compiledLayout c b).terminals[r.val]]? =
        some (.terminal n t) := by
      unfold retainedTerminal at h1
      cases h3 : (mosaicRequests c.key.requests)[(compiledLayout c b).terminals[r.val]]? with
      | none => rw [h3] at h1; cases h1
      | some q =>
        rw [h3] at h1
        cases q <;> try cases h1
        exact ⟨_, _, rfl⟩
    obtain ⟨F, hF⟩ := terminal_reach H.good H.dense H.ends H.bit hl h2 a
    refine ⟨F, hF.mono fun j h4 q d hq hd he hs => ?_⟩
    obtain rfl := Option.some.inj ((piece_get h2).symm.trans hq)
    exact h4 d hd (zero_of h2 he hs)
  obtain ⟨F₂, hs⟩ := finite_union (ι := Fin (compiledLayout c b).sweeps.length) (Q := fun r F j => ∀ q k d,
      pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) (compiledLayout c b).sweeps[r] = some q →
      sweepEntry (p.finite j ω) q k = some d → η * p.scale j ≤ d.disk.filling.1 → Reach F (p.finite j ω) (p.scale j) a d)
    (fun r F F' j h h1 q k d h2 h3 h4 => (h1 q k d h2 h3 h4).mono h) fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine ⟨∅, Eventually.of_forall fun j q k d hq => ?_⟩
      rw [h] at hq; cases hq
    · obtain ⟨a₀, v, S⟩ := swept_of H.good hl h1
      obtain ⟨F, hF⟩ := sweep_reach H.good S i hη a
      refine ⟨F, hF.mono fun j h3 q k d hq hd hper => ?_⟩
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      exact h3 k d hd hper
  refine ⟨F₁ ∪ F₂, ?_⟩
  filter_upwards [ht, hs, hbig] with j ht hs hbig d hd hst
  have hd₀ := hd
  change blockEntry c b _ _ m i = some d at hd
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  have hbig := hbig (not_le.1 hi)
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd
    have h1 : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    exact (ht r q d hq hd (hd₀.trans hd.symm) hst).mono Finset.subset_union_left
  · rw [hrr] at hd hbig
    have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    refine (hs r q k d hq hd ((hbig rfl).trans (le_of_eq ?_))).mono Finset.subset_union_right
    unfold sweepEntry at hd
    obtain ⟨c', -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    rw [P1295.detached_disk]
    have hw : actualSweep (p.finite j ω) (p.scale j) c.key.requests m (compiledLayout c b).sweeps[r] =
        q.events.map eventDecoration := by simp only [actualSweep, hq, Option.map_some, Option.getD_some]
    have key : ∀ (L : List (S08.RawMove × StepDecoration)) (k : ℕ) (hk : k < L.length),
        L = q.events.map eventDecoration → q.events[k]? = some e → L[k].2.2 = e.child.filling := by
      rintro L k hk rfl he
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 he
      rw [List.getElem_map, h2]; rfl
    exact congrArg (fun D : Filling => (D.1 : ℝ)) (key _ k.val k.isLt hw he)

theorem filterMap_range {α β : Type*} (f : α → β) (L : List α) :
    (List.range L.length).filterMap (fun k => (L[k]?).map f) = L.map f := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filterMap_cons_some (b := f a) (by simp), List.filterMap_map,
      List.map_cons, ← ih]
    congr 1

/-- The sweep disk of rank `k` of one sweep is macroscopic. -/
theorem nuisance_big (H : Nice p ω m) {h : ℕ} (hl : Legal p ω m h) {n a₀ : S12.Address} {v t u}
    (S : Swept p ω m h n a₀ v t u) (i k : ℕ) : ∃ η > 0, ∀ᶠ j in atTop, ∀ d,
      let q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)
      (((List.range q.events.length).filterMap (sweepEntry (p.finite j ω) q)).mergeSort
        (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[k]? = some d → η * p.scale j ≤ d.disk.filling.1 := by
  have shape : ∀ j c, mosaicCaller (p.finite j ω) n = some c →
      let q := readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)
      (List.range q.events.length).filterMap (sweepEntry (p.finite j ω) q) =
        q.events.map (detachedCaller (p.finite j ω).2.1 c) := by
    intro j c hc q
    rw [← filterMap_range]
    refine List.filterMap_congr fun k _ => ?_
    unfold sweepEntry
    rw [show mosaicCaller (p.finite j ω) q.request.address = some c from hc]
    cases q.events[k]? <;> rfl
  rcases sweep_steps H.good H.dense H.neutral S.node S.name hl.positive S.first S.last S.lt S.le with h1 | ⟨η, hη, h1⟩
  · obtain ⟨η, hη, h1⟩ := h1 (k + 1)
    refine ⟨η, hη, ?_⟩
    filter_upwards [h1, S.name] with j ⟨s, hs, hs'⟩ hf d q hd
    obtain ⟨c, hc⟩ : ∃ c, mosaicCaller (p.finite j ω) n = some c := by
      cases hc : mosaicCaller (p.finite j ω) n with
      | some c => exact ⟨c, rfl⟩
      | none =>
        obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
        obtain ⟨-, -, e, h5, -⟩ := hs' i hi
        rw [← trace_same hf] at h5
        simp [mosaicTrace, hc] at h5
    rw [shape j c hc] at hd
    refine sorted_big (fun d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => d.disk.filling.1) _
      (lt_of_lt_of_le (Nat.lt_of_succ_le hs) ?_) hd
    rw [List.countP_map]
    refine count_at _ _ (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) s fun i hi => ?_
    obtain ⟨h3, h4, e, h5, h6⟩ := hs' i hi
    refine ⟨h3, e, ?_, decide_eq_true ?_⟩
    · change (((mosaicTrace (p.finite j ω) n).drop (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).take
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u -
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t))[_]? = _
      rw [trace_same hf, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop, Nat.add_sub_cancel' h3]
      exact h5
    · rw [P505.detachedCaller_disk]; exact h6
  · refine ⟨η, hη, ?_⟩
    filter_upwards [h1, S.name] with j h1 hf d q hd
    have hm := List.mem_of_getElem? hd
    rw [List.mem_mergeSort] at hm
    obtain ⟨k', -, hd⟩ := List.mem_filterMap.1 hm
    unfold sweepEntry at hd
    obtain ⟨c', -, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
    obtain rfl := Option.some.inj hd
    change (((mosaicTrace (p.finite j ω) n).drop (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).take
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u -
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t))[_]? = _ at he
    rw [trace_same hf, List.getElem?_take] at he
    split_ifs at he with h2
    rw [List.getElem?_drop] at he
    rw [P505.detachedCaller_disk]
    exact h1 _ e (Nat.le_add_right _ _) (by omega) he

/-- **Entries of the nuisance part.** -/
theorem nuisance_reach (H : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (i : ℕ) (a : S12.Address) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j ω) (p.scale j) m none i = some d →
      (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m none i) → Reach F (p.finite j ω) (p.scale j) a d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  have open_entry : ∀ {x : PalmSample} {P : ℝ} {d}, cutEntry c x P m none i = some d →
      ∃ q, (finiteMosaicPieces x P c.key.requests m)[(Nat.unpair i).1]? = some q ∧
        (match q.request with
          | .terminal _ _ => if (Nat.unpair i).2 = 0 then terminalEntry x q else none
          | .sweep _ _ _ => (((List.range q.events.length).filterMap (sweepEntry x q)).mergeSort
              (fun a b => a.disk.filling.1 ≥ b.disk.filling.1))[(Nat.unpair i).2]?
          | _ => none) = some d := by
    intro x P d hd
    change nuisanceEntry c x P m i = some d at hd
    unfold nuisanceEntry at hd
    dsimp only at hd
    split at hd
    · cases hd
    · obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
      exact ⟨q, hq, hd⟩
  cases hq : (mosaicRequests c.key.requests)[(Nat.unpair i).1]? with
  | none =>
    refine ⟨∅, Eventually.of_forall fun j d hd => ?_⟩
    obtain ⟨q, h1, -⟩ := open_entry hd
    rw [piece_none hq] at h1; cases h1
  | some r =>
    have none_case : (∀ {x : PalmSample} {P : ℝ} {d}, cutEntry c x P m none i ≠ some d) → ∃ F : Finset S12.Address,
        ∀ᶠ j in atTop, ∀ d, cutEntry c (p.finite j ω) (p.scale j) m none i = some d →
        (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j ω) (p.scale j) m none i) → Reach F (p.finite j ω) (p.scale j) a d :=
      fun h => ⟨∅, Eventually.of_forall fun j d hd => absurd hd h⟩
    cases r with
    | terminal n t =>
      obtain ⟨F, hF⟩ := terminal_reach H.good H.dense H.ends H.bit hl hq a
      refine ⟨F, hF.mono fun j h d hd hs => ?_⟩
      obtain ⟨q, h1, h2⟩ := open_entry hd
      obtain rfl := Option.some.inj ((piece_get hq).symm.trans h1)
      change (if (Nat.unpair i).2 = 0 then _ else none) = some d at h2
      split_ifs at h2
      exact h d h2 (zero_of hq (hd.trans h2.symm) hs)
    | sweep n t u =>
      obtain ⟨a₀, v, S⟩ := swept_of H.good hl hq
      obtain ⟨η, hη, hbig⟩ := nuisance_big H hl S (Nat.unpair i).1 (Nat.unpair i).2
      obtain ⟨F, hF⟩ := sweep_reach H.good S (Nat.unpair i).1 hη a
      refine ⟨F, ?_⟩
      filter_upwards [hbig, hF] with j hbig hF d hd _
      obtain ⟨q, h1, h2⟩ := open_entry hd
      obtain rfl := Option.some.inj ((piece_get hq).symm.trans h1)
      have hm := List.mem_of_getElem? h2
      rw [List.mem_mergeSort] at hm
      obtain ⟨k', -, hd'⟩ := List.mem_filterMap.1 hm
      exact hF k' d hd' (hbig d h2)
    | fresh | bridge | face | chunk | central =>
      refine none_case fun {x P d} hd => ?_
      obtain ⟨q, h1, h2⟩ := open_entry hd
      obtain rfl := Option.some.inj ((piece_get hq).symm.trans h1)
      rw [P562.readMosaicPiece_request] at h2
      cases h2

end CriticalFK.P1665
