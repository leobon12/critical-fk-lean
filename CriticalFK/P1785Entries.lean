import CriticalFK.P1785Low

/-! P1785: what holds for the primary callers, and is kept by stopping, holds for the inherited entry of rank i of a
block. (The proof of `P1291.entries_firm` for any property.) Besides: present entries have positive perimeter. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1785
open S08 I01 P1153 P1291
open P1311 (Legal trace_same)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}
  {c : FiniteChartCode} {b : Fin c.blocks}

/-- A common number for finitely many eventual statements. -/
theorem common_nat {ι : Type*} [Finite ι] {Q : ι → ℕ → ℕ → Prop} (mono : ∀ r n n' j, n ≤ n' → Q r n j → Q r n' j)
    (h : ∀ r, ∃ n, ∀ᶠ j in atTop, Q r n j) : ∃ n, ∀ᶠ j in atTop, ∀ r, Q r n j := by
  choose n hn using h
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  exact ⟨N, (eventually_all.2 hn).mono fun j hj r => mono r _ _ j (hN ⟨r, rfl⟩) (hj r)⟩

/-- A property, with a constant, of callers of the finite maps at one sample. -/
abbrev Prp (p : PrimaryData Ω) (ω : Ω) := ℕ → (j : ℕ) → FanCaller (ST1.representative (p.finite j ω).2.1.1.1) → Prop

/-- Q holds for the primary callers; it implies R, also for a stopped caller. -/
structure Passes (p : PrimaryData Ω) (ω : Ω) (Q R : Prp p ω) : Prop where
  mono : ∀ {n n'} j d, n ≤ n' → Q n j d → Q n' j d
  mono' : ∀ {n n'} j d, n ≤ n' → R n j d → R n' j d
  weak : ∀ {n} j d, Q n j d → R n j d
  node : ∀ a, ∃ n, ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d → Q n j d
  stop : ∀ {n} j d l z, Good d → P872.before (P872.start (p.finite j ω).2.1 d) (callerTrace (p.finite j ω).2.1 d) l = some z →
    Q n j d → R n j (stopped d z)

variable {Q R : Prp p ω}

theorem children_pass (g : P1311.Good p ω) (H : Passes p ω Q R) {a : S12.Address} {v}
    (hv : (p.limit ω).tree a = .inr v) {η : ℝ} (hη : 0 < η) :
    ∃ n, ∀ᶠ j in atTop, ∀ d e, finiteCaller (p.finite j ω) a = some d →
      e ∈ requestTrace (p.finite j ω) a → η * p.scale j ≤ e.child.filling.1 →
      Q n j (detachedCaller (p.finite j ω).2.1 d e) := by
  set N := (P1153.finite_big (path v) ((life v).toReal + 2).toNNReal
    (show 0 < η / 4 by positivity)).toFinset with hN
  obtain ⟨n, h⟩ := common_nat (ι := Fin (N.card + 1))
    (Q := fun i n j => ∀ d, finiteCaller (p.finite j ω) (P873.child a i) = some d → Q n j d)
    (fun r n n' j h1 h2 d hd => H.mono j d h1 (h2 d hd)) (fun r => H.node (P873.child a r))
  refine ⟨n, ?_⟩
  filter_upwards [h, good_matched g hv (show 0 < η / 4 by positivity),
    g.scale.eventually_gt_atTop 0, g.ring a (η / 2) (by positivity)] with j h1 ⟨R', M⟩ hP hr c e hc he hbig
  obtain ⟨i₀, hi⟩ := List.getElem?_of_mem he
  have ht : requestTrace (p.finite j ω) a = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc]
  have h2 := (child_size (ht ▸ he) (by positivity) (hr e he)).1
  obtain ⟨i, h3, h4⟩ := child_rank M hP hc (δ := η / 2) (m := η / 2) (by positivity) (by positivity)
    hr (N := N) (fun τ h5 h6 => by
      rw [hN, Set.Finite.mem_toFinset]; exact ⟨h5, by linarith⟩) hi
    (by rw [add_halves]; exact hbig.trans h2)
  exact h1 ⟨i, by omega⟩ _ h4

theorem terminal_pass (g : P1311.Good p ω) (H : Passes p ω Q R) (hbit : ∀ j, (p.finite j ω).2.2.2 = false)
    {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t} (hr : (mosaicRequests h)[i]? = some (.terminal n t)) :
    ∃ N, ∀ᶠ j in atTop, ∀ d, terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d →
      d.fresh = false → R N j d := by
  have h0 := hl.at hr
  obtain ⟨a, v, hv, hf⟩ := P1311.follow g n (h0.mono fun j hj => P1311.state_caller hj.2.1)
  obtain ⟨N, h1⟩ := H.node a
  refine ⟨N, ?_⟩
  filter_upwards [h1, hf] with j h1 hf d hd hfresh
  unfold terminalEntry at hd
  obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc' : mosaicCaller (p.finite j ω) n = some c' := hc'
  have h2 := h1 c' (hf ▸ hc')
  split_ifs at hd with h3
  · obtain rfl := Option.some.inj hd
    exact H.weak j _ h2
  · obtain rfl := Option.some.inj hd
    obtain ⟨z, hz, hD⟩ := Option.map_eq_some_iff.1 hD
    rw [ite_eq_right (by
      rintro ⟨q1, q2⟩
      refine h3 ⟨q1, ?_⟩
      have hc'' : mosaicCaller (p.finite j ω) (readMosaicPiece (p.finite j ω) (p.scale j)
        (mosaicRequests h) m i (.terminal n t)).request.address = some c' := hc'
      simpa [hc''] using q2)] at hD
    subst hD
    have hz' : mosaicState (p.finite j ω) n
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t) = some z := hz
    rw [P874.requestState_eq hc', P874.requestTrace_eq hc'] at hz'
    exact H.stop j _ _ _ (mosaic_good (hbit j) hc') hz' h2

/-- **Every inherited entry of rank i** has the property from some size on. -/
theorem entries_pass (g : P1311.Good p ω) (H : Passes p ω Q R) (hd : Dense p ω) (hN : Neutral p ω m)
    (hbit : ∀ j, (p.finite j ω).2.2.2 = false)
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : ℕ) :
    ∃ N, ∀ᶠ j in atTop, ∀ d, blockEntry c b (p.finite j ω) (p.scale j) m i = some d → d.fresh = false → R N j d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) g hd hN hl i
  have ht : ∀ r : Fin (compiledLayout c b).terminals.length, ∃ N, ∀ᶠ j in atTop,
      ∀ q d, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r]]? = some q → terminalEntry (p.finite j ω) q = some d →
      d.fresh = false → R N j d := fun r => by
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
    obtain ⟨N, h3⟩ := terminal_pass g H hbit hl h2
    refine ⟨N, h3.mono fun j h4 q d hq hd => ?_⟩
    have h5 : (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r.val]]? = some (readMosaicPiece (p.finite j ω) (p.scale j)
          (mosaicRequests c.key.requests) m (compiledLayout c b).terminals[r.val] (.terminal n t)) := by
      simp [finiteMosaicPieces, List.getElem?_zipIdx, h2]
    obtain rfl := Option.some.inj (h5.symm.trans hq)
    exact h4 d hd
  have hs : ∀ r : Fin (compiledLayout c b).sweeps.length, ∃ N, ∀ᶠ j in atTop,
      ∀ q k d, pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)
        (compiledLayout c b).sweeps[r] = some q → sweepEntry (p.finite j ω) q k = some d →
      η * p.scale j ≤ d.disk.filling.1 → R N j d := fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine ⟨1, Eventually.of_forall fun j q k d hq => ?_⟩
      rw [h] at hq; cases hq
    · obtain ⟨a, v, S⟩ := swept_of g hl h1
      obtain ⟨N, h3⟩ := children_pass g H S.node hη
      refine ⟨N, ?_⟩
      filter_upwards [h3, S.name] with j h3 hf q k d hq hd hper
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      unfold sweepEntry at hd
      obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain rfl := Option.some.inj hd
      have hc' : mosaicCaller (p.finite j ω) n = some c' := hc'
      have hmem := List.mem_of_getElem? (P1118.sweep_event rfl he)
      rw [trace_same hf] at hmem
      rw [P1295.detached_disk] at hper
      exact H.weak j _ (h3 c' e (hf ▸ hc') hmem hper)
  obtain ⟨N₁, ht⟩ := common_nat (Q := fun r N j =>
      ∀ q d, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r]]? = some q → terminalEntry (p.finite j ω) q = some d →
      d.fresh = false → R N j d)
    (fun r n n' j h1 h2 q d h3 h4 h5 => H.mono' j d h1 (h2 q d h3 h4 h5)) ht
  obtain ⟨N₂, hs⟩ := common_nat (Q := fun r N j =>
      ∀ q k d, pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)
        (compiledLayout c b).sweeps[r] = some q → sweepEntry (p.finite j ω) q k = some d →
      η * p.scale j ≤ d.disk.filling.1 → R N j d)
    (fun r n n' j h1 h2 q k d h3 h4 h5 => H.mono' j d h1 (h2 q k d h3 h4 h5)) hs
  refine ⟨max N₁ N₂, ?_⟩
  filter_upwards [ht, hs, hbig, hr] with j ht hs hbig hr d hd hf
  have hI := entry_inherited (hbit j) hr hd hf
  unfold blockEntry at hd
  split_ifs at hd with hi
  dsimp only at hd
  have hbig := hbig (not_le.1 hi)
  rw [hI.filling] at hbig
  rcases P1295.blockDisk_mem (P1340.diskAt_mem hi) with ⟨r, hrr⟩ | ⟨r, k, hrr⟩
  · rw [hrr] at hd
    have h1 : (compiledLayout c b).terminals[r.val]? = some (compiledLayout c b).terminals[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [Bool.false_eq_true, ite_false, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    exact H.mono' j d (le_max_left _ _) (ht r q d hq hd hf)
  · rw [hrr] at hd hbig
    have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    exact H.mono' j d (le_max_right _ _) (hs r q k d hq hd (hbig rfl))

end CriticalFK.P1785
