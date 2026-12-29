import CriticalFK.P1665Entries
import CriticalFK.P1785Entry

/-! H21, one shared step for `P1825.Gap1`, `Gap2`, `Gap3`: for `a ≠ []` the caller at `a` below an entry of a
chart IS (as a record: disk, key, rims, source) a caller of the primary tree, at one of finitely many addresses
which do not depend on the size. `P1665.block_reach` says it for the paths only; the proofs are the same ones. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.H21
open S03 S08 S48 I01 P656 P1153 P1311 P1291 P1665

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

theorem child_ne (a : S12.Address) (i : ℕ) : P873.child a i ≠ [] := by
  unfold P873.child
  split_ifs <;> simp

theorem under_ne (r : List ℕ) : ∀ a : S12.Address, a ≠ [] → under a r ≠ [] := by
  induction r with
  | nil => exact fun a h => h
  | cons i r ih => exact fun a _ => ih _ (child_ne a i)

theorem under_ne' {r : List ℕ} (hr : r ≠ []) (a : S12.Address) : under a r ≠ [] := by
  obtain ⟨i, r, rfl⟩ := List.exists_cons_of_ne_nil hr
  exact under_ne r _ (child_ne a i)

/-- The node `a` below the caller `d` is a caller of the primary tree at an address in `F`, not the root. -/
def Same (F : Finset S12.Address) (x : PalmSample) (a : S12.Address)
    (d : FanCaller (ST1.representative x.2.1.1.1)) : Prop :=
  ∀ d', descendCaller x.2.1 d a = some d' → ∃ b ∈ F, b ≠ [] ∧ finiteCaller x b = some d'

theorem Same.mono {F F' : Finset S12.Address} (h : F ⊆ F') {x a} {d : FanCaller (ST1.representative x.2.1.1.1)}
    (H : Same F x a d) : Same F' x a d := fun d' hd => by
  obtain ⟨b, hb, H⟩ := H d' hd; exact ⟨b, h hb, H⟩

theorem same_of {F : Finset S12.Address} {x : PalmSample} {a b : S12.Address} {d}
    (hd : finiteCaller x b = some d) (hF : under b a ∈ F) (hb : under b a ≠ []) : Same F x a d := fun d' h =>
  ⟨_, hF, hb, by rw [finiteCaller_under, hd]; exact h⟩

/-- No node of the limit tree has life 0. -/
def Lives (p : PrimaryData Ω) (ω : Ω) : Prop := ∀ a v, (p.limit ω).tree a = .inr v → 0 < v.2.2.2.2.1

/-- A caller with a step which is stopped before its first step has literally the same children. -/
theorem start_same {k : ℕ} {x : FiniteSample k} {c : FanCaller (ST1.representative x.1.1)} (hc : CallerValid c)
    (h0 : 0 < (callerTrace x c).length) {a : S12.Address} (ha : a ≠ []) :
    descendCaller x (stopped c (P872.start x c)) a = descendCaller x c a := by
  obtain ⟨i, r, rfl⟩ := List.exists_cons_of_ne_nil ha
  cases ht : c.target x with
  | none => simp [callerTrace, ht] at h0
  | some t =>
    have ht' := (start_target hc).trans ht
    have htr : callerTrace x (stopped c (P872.start x c)) = callerTrace x c := by
      rw [(stopped_trace hc start_before ht').1, List.drop_zero]
    have hp : 0 < c.disk.filling.1 := by have := target_perimeter hc (by simp [ht]); omega
    have hin : ∀ u ∈ c.eligible, u ∈ (P872.start x c).pointedDisk.boundary := fun u hu =>
      ((start_disk hc hp).2.1 u).2 (hc.2.1 u hu)
    have hch : callerChildren x (stopped c (P872.start x c)) = callerChildren x c :=
      children_congr htr (fun e _ => detached_same e fun _ _ _ u hu _ => hin u hu)
        (terminal_same hc start_before ht' h0 fun _ _ u hu _ => hin u hu)
    simp only [descendCaller, hch]

/-- **Entries of a terminal.** -/
theorem terminal_same (g : P1311.Good p ω) (hd : Dense p ω) (hE : Ends p ω m) (hL : Lives p ω)
    (hbit : ∀ j, (p.finite j ω).2.2.2 = false) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) {a : S12.Address} (ha : a ≠ []) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d, terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d →
      Same F (p.finite j ω) a d := by
  have h0 := hl.at hr
  obtain ⟨a₀, v, hv, hf⟩ := follow g n (h0.mono fun j hj => state_caller hj.2.1)
  by_cases ht : t = .start
  · subst ht
    refine ⟨{under a₀ a}, ?_⟩
    filter_upwards [hf, (P872.present_ae (g.node a₀)).2 v hv (hL a₀ v hv)] with j hf ⟨c', h1, h2⟩ d hd
    obtain ⟨c, z, hc, hz, h3⟩ := entry_cases hd
    have hc' := hf ▸ hc
    obtain rfl := Option.some.inj (h1.symm.trans hc')
    rcases h3 with ⟨rfl, -⟩ | rfl
    · exact same_of hc' (Finset.mem_singleton_self _) (under_ne' ha a₀)
    · obtain rfl : P872.start (p.finite j ω).2.1 c' = z := by
        have hz : mosaicState (p.finite j ω) n 0 = some z := hz
        rw [P874.requestState_zero hc] at hz
        exact Option.some.inj hz
      intro d' hd'
      rw [start_same (mosaic_good (hbit j) hc).1 h2 ha] at hd'
      exact same_of hc' (Finset.mem_singleton_self _) (under_ne' ha a₀) d' hd'
  set S := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t with hS
  have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t ∧ 0 < S j := by
    refine h0.mono fun j hj => ?_
    have hj := hj.2.2.2
    rw [P562.readMosaicPiece_request] at hj
    exact ⟨hj.1, hj.2 ht⟩
  obtain ⟨k, r, rfl⟩ := List.exists_cons_of_ne_nil ha
  have hle : ∀ᶠ j in atTop, S j ≤ (requestTrace (p.finite j ω) a₀).length := by
    filter_upwards [h0, hf] with j hj hf
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.2.1
    obtain ⟨c, hc⟩ := state_caller hj.2.1
    rw [← trace_same hf]
    exact state_le hc (show mosaicState (p.finite j ω) n (S j) = some z from hz)
  obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hl.positive (hV.mono fun j h => h.1)
  obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node a₀) (g.life a₀ v hv)
  have hT := T_atTop g.scale
  have hσl : (σ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hσ hlen (by
    filter_upwards [hle, hT.eventually_gt_atTop 0] with j h1 h2
    exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
  have hσ' : (σ : ℝ) < (life v).toReal := by
    refine lt_of_le_of_ne hσl fun he => ?_
    obtain ⟨e1, e2⟩ := hE a₀ v hv
    rcases kσ with ⟨h1, -⟩ | ⟨lo, hi, k, rfl, h1, h2, -⟩ | ⟨h1, -⟩
    · exact ht h1
    · exact e2 lo hi k h1 (h2.symm.trans he)
    · refine h1 ?_
      have : σ = (life v).toNNReal := by
        rw [← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal]; exact he
      rw [this]; exact e1
  have hlt : ∀ᶠ j in atTop, S j < (requestTrace (p.finite j ω) a₀).length := by
    filter_upwards [hσ.eventually_lt hlen hσ', hT.eventually_gt_atTop 0] with j h1 h2
    exact_mod_cast (div_lt_div_iff_of_pos_right h2).1 h1
  obtain ⟨η, hη, hM⟩ := many_of g hd hv (τ := (life v).toNNReal)
    (by rw [← NNReal.coe_lt_coe, ENNReal.coe_toNNReal_eq_toReal]; exact hσ')
    (by rw [ENNReal.coe_toNNReal_eq_toReal]) hσ
    (by rw [ENNReal.coe_toNNReal_eq_toReal]; exact hlen) (k + 1)
  obtain ⟨B, hB⟩ := kids_bounded g hv hη
  refine ⟨(Finset.range (B + 1)).image fun i => under (P873.child a₀ i) r, ?_⟩
  filter_upwards [hV, hlt, hM, hB, hf] with j ⟨_, hpos⟩ hlt ⟨s, hs, hs'⟩ hB hf d hd
  obtain ⟨c, z, hc, hz, h1⟩ := entry_cases hd
  obtain rfl := h1.resolve_left fun h => hpos.ne' h.2
  have hc' := hf ▸ hc
  have htr : requestTrace (p.finite j ω) a₀ = callerTrace (p.finite j ω).2.1 c := by simp [requestTrace, hc']
  have hcv := (mosaic_good (hbit j) hc).1
  rw [htr] at hlt
  obtain ⟨k1, k2⟩ := stopped_children hc hcv hz hlt
  intro d' hd'
  obtain ⟨b, hb, hd'⟩ := Option.bind_eq_some_iff.1 hd'
  have hz' : P872.before (P872.start (p.finite j ω).2.1 c) (callerTrace (p.finite j ω).2.1 c) (S j) = some z := by
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz
  obtain ⟨t', ht'⟩ : ∃ t', (stopped (x := (p.finite j ω).2.1) c z).target (p.finite j ω).2.1 = some t' := by
    cases h2 : (stopped (x := (p.finite j ω).2.1) c z).target (p.finite j ω).2.1 with
    | none => rw [no_children h2] at hb; simp at hb
    | some t' => exact ⟨t', rfl⟩
  have hbig : η * p.scale j ≤ b.disk.filling.1 := by
    refine sorted_big (fun d : FanCaller (ST1.representative (p.finite j ω).2.1.1.1) => d.disk.filling.1) _
      (lt_of_lt_of_le (Nat.lt_of_succ_le hs) ?_) hb
    rw [List.countP_append, List.countP_map, (stopped_trace hcv hz' ht').1]
    refine le_trans ?_ (Nat.le_add_right _ _)
    refine count_at _ _ (S j) s fun i hi => ?_
    obtain ⟨h3, -, e, h5, h6⟩ := hs' i hi
    rw [htr] at h5
    refine ⟨h3, e, by rw [List.getElem?_drop, Nat.add_sub_cancel' h3]; exact h5, decide_eq_true ?_⟩
    rw [P505.detachedCaller_disk]; exact h6
  obtain ⟨i, hi, h4⟩ := hB c b hc' (k2 b (List.mem_of_getElem? hb)) hbig
  exact same_of h4 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩) (under_ne _ _ (child_ne _ _)) d' hd'

/-- **Entries of a sweep** with macroscopic perimeter. -/
theorem sweep_same (g : P1311.Good p ω) {h : ℕ} {n a₀ : S12.Address} {v t u} (S : Swept p ω m h n a₀ v t u)
    (i : ℕ) {η : ℝ} (hη : 0 < η) (a : S12.Address) :
    ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ k d, sweepEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)) k = some d →
      η * p.scale j ≤ d.disk.filling.1 → Same F (p.finite j ω) a d := by
  obtain ⟨B, hB⟩ := kids_bounded g S.node hη
  refine ⟨(Finset.range (B + 1)).image fun i => under (P873.child a₀ i) a, ?_⟩
  filter_upwards [hB, S.name] with j hB hf k d hd hper
  unfold sweepEntry at hd
  obtain ⟨c, hc, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.1 hd
  obtain rfl := Option.some.inj hd
  have hc : mosaicCaller (p.finite j ω) n = some c := hc
  have hmem := List.mem_of_getElem? (P1118.sweep_event rfl he)
  rw [P874.requestTrace_eq hc] at hmem
  obtain ⟨i, hi, h4⟩ := hB c _ (hf ▸ hc) (by
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem hmem)) hper
  exact same_of h4 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩) (under_ne _ _ (child_ne _ _))

/-- **Entries of a block.** -/
theorem block_same (H : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (hL : Lives p ω) (b : Fin c.blocks) (i : ℕ) {a : S12.Address} (ha : a ≠ []) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j ω) (p.scale j) m (some b) i = some d →
      Same F (p.finite j ω) a d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) H.good H.dense H.neutral hl i
  obtain ⟨F₁, ht⟩ := P1665.finite_union (ι := Fin (compiledLayout c b).terminals.length) (Q := fun r F j => ∀ q d,
      (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[(compiledLayout c b).terminals[r]]? = some q →
      terminalEntry (p.finite j ω) q = some d →
      cutEntry c (p.finite j ω) (p.scale j) m (some b) i = terminalEntry (p.finite j ω) q →
      Same F (p.finite j ω) a d)
    (fun r F F' j h h1 q d h2 h3 h4 => (h1 q d h2 h3 h4).mono h) fun r => by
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
    obtain ⟨F, hF⟩ := terminal_same H.good H.dense H.ends hL H.bit hl h2 ha
    refine ⟨F, hF.mono fun j h4 q d hq hd _ => ?_⟩
    obtain rfl := Option.some.inj ((piece_get h2).symm.trans hq)
    exact h4 d hd
  obtain ⟨F₂, hs⟩ := P1665.finite_union (ι := Fin (compiledLayout c b).sweeps.length) (Q := fun r F j => ∀ q k d,
      pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) (compiledLayout c b).sweeps[r] = some q →
      sweepEntry (p.finite j ω) q k = some d → η * p.scale j ≤ d.disk.filling.1 → Same F (p.finite j ω) a d)
    (fun r F F' j h h1 q k d h2 h3 h4 => (h1 q k d h2 h3 h4).mono h) fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine ⟨∅, Eventually.of_forall fun j q k d hq => ?_⟩
      rw [h] at hq; cases hq
    · obtain ⟨a₀, v, S⟩ := swept_of H.good hl h1
      obtain ⟨F, hF⟩ := sweep_same H.good S i hη a
      refine ⟨F, hF.mono fun j h3 q k d hq hd hper => ?_⟩
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      exact h3 k d hd hper
  refine ⟨F₁ ∪ F₂, ?_⟩
  filter_upwards [ht, hs, hbig] with j ht hs hbig d hd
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
    exact (ht r q d hq hd (hd₀.trans hd.symm)).mono Finset.subset_union_left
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

/-- **Entries of the nuisance part.** -/
theorem nuisance_same (H : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (hL : Lives p ω) (i : ℕ) {a : S12.Address} (ha : a ≠ []) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
      cutEntry c (p.finite j ω) (p.scale j) m none i = some d →
      Same F (p.finite j ω) a d := by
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
        Same F (p.finite j ω) a d :=
      fun h => ⟨∅, Eventually.of_forall fun j d hd => absurd hd h⟩
    cases r with
    | terminal n t =>
      obtain ⟨F, hF⟩ := terminal_same H.good H.dense H.ends hL H.bit hl hq ha
      refine ⟨F, hF.mono fun j h d hd => ?_⟩
      obtain ⟨q, h1, h2⟩ := open_entry hd
      obtain rfl := Option.some.inj ((piece_get hq).symm.trans h1)
      change (if (Nat.unpair i).2 = 0 then _ else none) = some d at h2
      split_ifs at h2
      exact h d h2
    | sweep n t u =>
      obtain ⟨a₀, v, S⟩ := swept_of H.good hl hq
      obtain ⟨η, hη, hbig⟩ := nuisance_big H hl S (Nat.unpair i).1 (Nat.unpair i).2
      obtain ⟨F, hF⟩ := sweep_same H.good S (Nat.unpair i).1 hη a
      refine ⟨F, ?_⟩
      filter_upwards [hbig, hF] with j hbig hF d hd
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

/-- **For almost every sample of the stable chart event**: every caller below an entry, the root of the entry left
out, is a caller of the primary tree at one of finitely many addresses, none of them the root. -/
theorem same_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsMarkedPrimaryExtraction p)
    (c : FiniteChartCode) (bound : ℕ) : ∀ᵐ z ∂limitChartMeasure p c bound, ∀ (b : Option (Fin c.blocks)) (i : ℕ)
      (a : S12.Address), a ≠ [] → ∃ F : Finset S12.Address, ∀ᶠ j in atTop, ∀ d,
        cutEntry c (p.finite j z.1) (p.scale j) z.2 b i = some d → Same F (p.finite j z.1) a d := by
  filter_upwards [P1785.fine_ae h1 h3 hp c bound, ae_restrict_of_ae (P1665.ends_ae h1 h3 hp)] with z g hE b i a ha
  have hL : Lives p z.1 := fun a v hv => (P1160.node_good g.typ.conv.good hv).life_pos
  cases b with
  | none => exact nuisance_same ⟨g.good, g.dense, g.neutral, hE, g.bit⟩ g.real hL i ha
  | some b => exact block_same ⟨g.good, g.dense, g.neutral, hE, g.bit⟩ g.real hL b i ha

end CriticalFK.H21
