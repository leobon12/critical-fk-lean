import CriticalFK.P1291Block
import CriticalFK.P1340Entry

/-! P1291: at a stable chart every inherited entry of rank i is firm from some size on. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1291
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks}

/-- What is known of a sweep request which is legal from some size on. -/
structure Swept (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) (n a : S12.Address)
    (v : S12.PrimaryNode) (t u : MosaicTime) : Prop where
  node : (p.limit ω).tree a = .inr v
  name : P873.Follows p ω n a
  first : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t
  last : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n u
  lt : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t <
    requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u
  le : ∀ᶠ j in atTop, requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u ≤
    (requestTrace (p.finite j ω) a).length

theorem swept_of (g : P1311.Good p ω) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t u}
    (hr : (mosaicRequests h)[i]? = some (.sweep n t u)) : ∃ a v, Swept p ω m h n a v t u := by
  have h0 := hl.at hr
  obtain ⟨a, v, hv, hf⟩ := follow g n (h0.mono fun j hj => state_caller hj.2.1)
  have h1 : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t ∧
      ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n u ∧
      requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t <
        requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u ∧
      (((mosaicTrace (p.finite j ω) n).drop
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).take
        (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u -
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t)).length =
        requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n u -
          requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
    refine h0.mono fun j hj => ?_
    have hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    exact hj
  refine ⟨a, v, hv, hf, h1.mono fun j h => h.1, h1.mono fun j h => h.2.1,
    h1.mono fun j h => h.2.2.1, ?_⟩
  filter_upwards [h1, hf] with j ⟨_, _, h2, h3⟩ h4
  rw [trace_same h4, List.length_take, List.length_drop] at h3
  omega

/-- The steps of a sweep as decorations of the block. -/
theorem swept_steps {x : PalmSample} {P : ℝ} {h s i : ℕ} {n a t u}
    (hq : pieceWithSweep (finiteMosaicPieces x P h m) s =
      some (readMosaicPiece x P (mosaicRequests h) m i (.sweep n t u)))
    (hf : mosaicCaller x n = finiteCaller x a)
    (hle : requestStep x P (mosaicRequests h) m n u ≤ (requestTrace x a).length) :
    (actualSweep x P h m s).length = requestStep x P (mosaicRequests h) m n u -
        requestStep x P (mosaicRequests h) m n t ∧
      ∀ k (hk : k < (actualSweep x P h m s).length), ∃ e,
        (requestTrace x a)[requestStep x P (mosaicRequests h) m n t + k]? = some e ∧
        (actualSweep x P h m s)[k].2.2 = e.child.filling := by
  have hw : actualSweep x P h m s = (((requestTrace x a).drop
      (requestStep x P (mosaicRequests h) m n t)).take (requestStep x P (mosaicRequests h) m n u -
        requestStep x P (mosaicRequests h) m n t)).map eventDecoration := by
    simp only [actualSweep, hq, Option.map_some, Option.getD_some]
    rw [← trace_same hf]
    rfl
  have hlen : (actualSweep x P h m s).length = requestStep x P (mosaicRequests h) m n u -
        requestStep x P (mosaicRequests h) m n t := by
    rw [hw, List.length_map, List.length_take, List.length_drop]; omega
  refine ⟨hlen, fun k hk => ?_⟩
  have h1 : requestStep x P (mosaicRequests h) m n t + k < (requestTrace x a).length := by omega
  refine ⟨_, List.getElem?_eq_getElem h1, ?_⟩
  have h2 : (actualSweep x P h m s)[k]? = some (eventDecoration (requestTrace x a)[
      requestStep x P (mosaicRequests h) m n t + k]) := by
    rw [hw, List.getElem?_map, List.getElem?_take, ite_eq_left (by omega), List.getElem?_drop,
      List.getElem?_eq_getElem h1]
    rfl
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  rw [h4]; rfl

variable {c : FiniteChartCode} {b : Fin c.blocks}

/-- The disks of one sweep of the block. -/
def sweepDisks (a : BlockAtom c b) (r : Fin (compiledLayout c b).sweeps.length) : List BlockDisk :=
  List.ofFn fun k : Fin (a.1.1.1.1 r) => ((a.1.1.1.2 r k).2.2, (true, r.val, k.val))

/-- **Two kinds of sweeps**, in the language of the block. -/
theorem sweep_kinds (g : P1311.Good p ω) (hd : Dense p ω) (hN : Neutral p ω m)
    (hl : Legal p ω m c.key.requests) (r : Fin (compiledLayout c b).sweeps.length) :
    (∀ N : ℕ, ∃ η > 0, ∀ᶠ j in atTop, N ≤
      (sweepDisks (actualBlockAtom c b (p.finite j ω) (p.scale j) m) r).countP
        fun x => decide (η * p.scale j ≤ (x.1.1 : ℝ))) ∨
    ∃ η > 0, ∀ᶠ j in atTop,
      ∀ k, η * p.scale j ≤ (((actualBlockAtom c b (p.finite j ω) (p.scale j) m).1.1.1.2 r k).2.2.1 : ℝ) := by
  rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
  · right
    refine ⟨1, one_pos, Eventually.of_forall fun j k => ?_⟩
    exfalso
    have hk : k.val < (actualSweep (p.finite j ω) (p.scale j) c.key.requests m
      (compiledLayout c b).sweeps[r]).length := k.isLt
    have h' := h (p.finite j ω) (p.scale j) m
    simp only [Fin.getElem_fin] at h'
    simp only [actualSweep, Fin.getElem_fin] at hk
    rw [h'] at hk
    simp at hk
  · obtain ⟨a, v, S⟩ := swept_of g hl h1
    rcases sweep_steps g hd hN S.node S.name hl.positive S.first S.last S.lt S.le with H | ⟨η, hη, H⟩
    · left
      intro N
      obtain ⟨η, hη, H⟩ := H N
      refine ⟨η, hη, ?_⟩
      filter_upwards [H, S.name, S.le] with j ⟨s, hs, hs'⟩ hf hle
      obtain ⟨e1, e2⟩ := swept_steps (h2 (p.finite j ω) (p.scale j) m) hf hle
      set l := requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n t
      have hinj : Set.InjOn (fun i => i - l) (s : Set ℕ) := by
        intro i hi i' hi' h
        have := (hs' i hi).1; have := (hs' i' hi').1
        dsimp only at h
        omega
      rw [← Finset.card_image_of_injOn hinj] at hs
      refine hs.trans (count_ofFn _ _ _ fun k hk => ?_)
      obtain ⟨i', hi', rfl⟩ := Finset.mem_image.1 hk
      obtain ⟨h3, h4, e, h5, h6⟩ := hs' i' hi'
      have hk : i' - l < (actualSweep (p.finite j ω) (p.scale j) c.key.requests m
        (compiledLayout c b).sweeps[r]).length := by rw [e1]; omega
      refine ⟨hk, decide_eq_true ?_⟩
      obtain ⟨e', h7, h8⟩ := e2 _ hk
      rw [Nat.add_sub_cancel' h3, h5] at h7
      cases h7
      exact h6.trans (le_of_eq (congrArg (fun D : Filling => (D.1 : ℝ)) h8.symm))
    · right
      refine ⟨η, hη, ?_⟩
      filter_upwards [H, S.name, S.le] with j H hf hle k
      obtain ⟨e1, e2⟩ := swept_steps (h2 (p.finite j ω) (p.scale j) m) hf hle
      have hk : k.val < (actualSweep (p.finite j ω) (p.scale j) c.key.requests m
        (compiledLayout c b).sweeps[r]).length := k.isLt
      obtain ⟨e, h7, h8⟩ := e2 _ hk
      refine (H _ e (Nat.le_add_right _ _) (by omega) h7).trans (le_of_eq ?_)
      exact congrArg (fun D : Filling => (D.1 : ℝ)) h8.symm

/-- **The sweep disk of rank i is macroscopic.** -/
theorem rank_big (g : P1311.Good p ω) (hd : Dense p ω) (hN : Neutral p ω m)
    (hl : Legal p ω m c.key.requests) (i : ℕ) : ∃ η > 0, ∀ᶠ j in atTop,
      i < (blockDisks (actualBlockAtom c b (p.finite j ω) (p.scale j) m)).length →
      (blockDiskAt (actualBlockAtom c b (p.finite j ω) (p.scale j) m) i).2.1 = true →
      η * p.scale j ≤ (blockDiskAt (actualBlockAtom c b (p.finite j ω) (p.scale j) m) i).1.1 := by
  by_cases h : ∃ r : Fin (compiledLayout c b).sweeps.length, ∀ N : ℕ, ∃ η > 0, ∀ᶠ j in atTop, N ≤
      (sweepDisks (actualBlockAtom c b (p.finite j ω) (p.scale j) m) r).countP
        fun x => decide (η * p.scale j ≤ (x.1.1 : ℝ))
  · obtain ⟨r, h⟩ := h
    obtain ⟨η, hη, h⟩ := h (i + 1)
    refine ⟨η, hη, h.mono fun j hj hi hs => ?_⟩
    set A := actualBlockAtom c b (p.finite j ω) (p.scale j) m
    have hat : (blockDisks A)[i]? = some (blockDiskAt A i) := by
      unfold blockDiskAt; rw [List.getElem?_eq_getElem hi]; rfl
    unfold blockDisks at hat
    rw [List.getElem?_append] at hat
    split_ifs at hat with h1
    · obtain ⟨k, hk⟩ := List.mem_ofFn.1 (List.mem_of_getElem? hat)
      rw [← hk] at hs; cases hs
    · refine sorted_big (fun x : BlockDisk => x.1.1) _ (lt_of_lt_of_le
        (b := (sweepDisks A r).countP fun x => decide (η * p.scale j ≤ (x.1.1 : ℝ))) ?_ ?_) hat
      · omega
      · rw [List.countP_flatMap]
        exact List.le_sum_of_mem (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)
  · push Not at h
    have h' : ∀ r : Fin (compiledLayout c b).sweeps.length, ∃ η > 0, ∀ᶠ j in atTop, 0 ≤ p.scale j →
        ∀ k, η * p.scale j ≤
          (((actualBlockAtom c b (p.finite j ω) (p.scale j) m).1.1.1.2 r k).2.2.1 : ℝ) := fun r => by
      rcases sweep_kinds g hd hN hl r with h1 | ⟨η, hη, h1⟩
      · obtain ⟨N, hN⟩ := h r
        obtain ⟨η, hη, h2⟩ := h1 N
        exact absurd h2 (Filter.not_eventually.2 ((hN η hη).mono fun j h => not_le.2 h))
      · exact ⟨η, hη, h1.mono fun j h _ => h⟩
    obtain ⟨η, hη, h2⟩ := common (Q := fun r η j => 0 ≤ p.scale j → ∀ k, η * p.scale j ≤
          (((actualBlockAtom c b (p.finite j ω) (p.scale j) m).1.1.1.2 r k).2.2.1 : ℝ))
        (fun r δ δ' j h1 h2 hP k => (mul_le_mul_of_nonneg_right h1 hP).trans (h2 hP k)) h'
    refine ⟨η, hη, ?_⟩
    filter_upwards [h2, g.scale.eventually_ge_atTop 0] with j h3 hP hi hs
    rcases P1295.blockDisk_mem (P1340.diskAt_mem (not_le.2 hi)) with ⟨r, hr⟩ | ⟨r, k, hr⟩
    · rw [hr] at hs; cases hs
    · rw [hr]; exact h3 r hP k

/-- A stopped caller of a mosaic. -/
theorem terminal_firm (g : P1311.Good p ω) (hu : Upright p ω) (hbit : ∀ j, (p.finite j ω).2.2.2 = false)
    {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t} (hr : (mosaicRequests h)[i]? = some (.terminal n t))
    {ε : ℝ≥0} (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ j in atTop, ∀ d,
      terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d →
      d.fresh = false → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ := by
  have h0 := hl.at hr
  obtain ⟨a, v, hv, hf⟩ := follow g n (h0.mono fun j hj => state_caller hj.2.1)
  obtain ⟨δ, hδ, h1⟩ := address_firm g hu a hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h1, hf, g.scale.eventually_gt_atTop 1] with j h1 hf hP d hd hfresh
  unfold terminalEntry at hd
  obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨D, hD, hd⟩ := Option.bind_eq_some_iff.1 hd
  have hc' : mosaicCaller (p.finite j ω) n = some c' := hc'
  have h2 := h1 (by linarith) c' (hf ▸ hc')
  split_ifs at hd with h3
  · obtain rfl := Option.some.inj hd
    exact h2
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
    exact h2.stop hP hε (mosaic_good (hbit j) hc').1 hz'

/-- **Every inherited entry of rank i is firm** from some size on. -/
theorem entries_firm (g : P1311.Good p ω) (hu : Upright p ω) (hd : Dense p ω) (hN : Neutral p ω m)
    (hbit : ∀ j, (p.finite j ω).2.2.2 = false)
    (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (i : ℕ) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ j in atTop, ∀ d, blockEntry c b (p.finite j ω) (p.scale j) m i = some d →
      d.fresh = false → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) g hd hN hl i
  have ht : ∀ r : Fin (compiledLayout c b).terminals.length, ∃ δ > 0, ∀ᶠ j in atTop, 0 ≤ p.scale j →
      ∀ q d, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r]]? = some q → terminalEntry (p.finite j ω) q = some d →
      d.fresh = false → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ := fun r => by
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
    obtain ⟨δ, hδ, h3⟩ := terminal_firm g hu hbit hl h2 hε
    refine ⟨δ, hδ, h3.mono fun j h4 _ q d hq hd => ?_⟩
    have h5 : (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r.val]]? = some (readMosaicPiece (p.finite j ω) (p.scale j)
          (mosaicRequests c.key.requests) m (compiledLayout c b).terminals[r.val] (.terminal n t)) := by
      simp [finiteMosaicPieces, List.getElem?_zipIdx, h2]
    obtain rfl := Option.some.inj (h5.symm.trans hq)
    exact h4 d hd
  have hs : ∀ r : Fin (compiledLayout c b).sweeps.length, ∃ δ > 0, ∀ᶠ j in atTop, 0 ≤ p.scale j →
      ∀ q k d, pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)
        (compiledLayout c b).sweeps[r] = some q → sweepEntry (p.finite j ω) q k = some d →
      η * p.scale j ≤ d.disk.filling.1 → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ := fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine ⟨1, one_pos, Eventually.of_forall fun j _ q k d hq => ?_⟩
      rw [h] at hq; cases hq
    · obtain ⟨a, v, S⟩ := swept_of g hl h1
      obtain ⟨δ, hδ, h3⟩ := children_firm g hu S.node hε hη
      refine ⟨δ, hδ, ?_⟩
      filter_upwards [h3, S.name] with j h3 hf _ q k d hq hd hper
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      unfold sweepEntry at hd
      obtain ⟨c', hc', hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
      obtain rfl := Option.some.inj hd
      have hc' : mosaicCaller (p.finite j ω) n = some c' := hc'
      have hmem := List.mem_of_getElem? (P1118.sweep_event rfl he)
      rw [trace_same hf] at hmem
      rw [P1295.detached_disk] at hper
      exact h3 c' e (hf ▸ hc') hmem hper
  obtain ⟨δ₁, hδ₁, ht⟩ := common (Q := fun r δ j => 0 ≤ p.scale j →
      ∀ q d, (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[
        (compiledLayout c b).terminals[r]]? = some q → terminalEntry (p.finite j ω) q = some d →
      d.fresh = false → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ)
    (fun r δ δ' j h1 h2 hP q d h3 h4 h5 => (h2 hP q d h3 h4 h5).mono hP h1) ht
  obtain ⟨δ₂, hδ₂, hs⟩ := common (Q := fun r δ j => 0 ≤ p.scale j →
      ∀ q k d, pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)
        (compiledLayout c b).sweeps[r] = some q → sweepEntry (p.finite j ω) q k = some d →
      η * p.scale j ≤ d.disk.filling.1 → StepFirm (p.finite j ω).2.1 d (p.scale j) ε δ)
    (fun r δ δ' j h1 h2 hP q k d h3 h4 h5 => (h2 hP q k d h3 h4 h5).mono hP h1) hs
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  filter_upwards [ht, hs, hbig, hr, g.scale.eventually_ge_atTop 0] with j ht hs hbig hr hP d hd hf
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
    exact (ht r hP q d hq hd hf).mono hP (min_le_left _ _)
  · rw [hrr] at hd hbig
    have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    exact (hs r hP q k d hq hd (hbig rfl)).mono hP (min_le_right _ _)

end CriticalFK.P1291
