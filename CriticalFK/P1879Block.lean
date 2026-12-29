import CriticalFK.P1879Tidy
import CriticalFK.H21Reach

/-! P1879: the entries of a block which continue a list are tidy. A terminal is a caller stopped before the end of its route, a sweep gives
callers at finitely many primary addresses (`H21.sweep_same`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1879
open S03 S08 S48 I01 P656 P1153 P1311 P1291 P1665
open P1691 (exists_side)
open H21 (Lives)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- Both sides of the route at one address stay below a multiple of the scale. -/
theorem node_top (H : Calm p ω) (A : S12.Address) : ∃ C > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (p.finite j ω) A = some c →
    ∀ n q, ((P661.callerSides (p.finite j ω).2.1 c n).get q : ℝ) ≤ C * p.scale j := by
  obtain ⟨v, hv, -⟩ := P964.present H.typ.conv.good A
  obtain ⟨-, h2, h3⟩ := node_parts H.good.scale hv (H.good.node A) (H.good.life A v hv)
  set Λ := (life v).toReal
  have hΛ : 0 ≤ Λ := ENNReal.toReal_nonneg
  obtain ⟨B, -, hB⟩ := GMCTilings.CadlagPath.exists_bound (path v) (Λ + 2).toNNReal
  refine ⟨|B| + 1, by positivity, ?_⟩
  filter_upwards [h2.eventually_lt_const (lt_add_one Λ), h3 1 one_pos (Λ + 2).toNNReal, H.good.scale.eventually_gt_atTop 1]
    with j k2 k3 hj c hc n s
  rw [show requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c by simp [requestTrace, hc]] at k2
  obtain ⟨l, l1, l2⟩ := k3 c hc
  have hτ := P163.clock_pos hj
  have hP0 : 0 < p.scale j := by linarith
  set N := (callerTrace (p.finite j ω).2.1 c).length
  rw [P1785.sides_min]
  set m := min n N
  let q : ℝ≥0 := ⟨m / F05.peelingTime (p.scale j), by positivity⟩
  have hq : (q : ℝ) * F05.peelingTime (p.scale j) = m := div_mul_cancel₀ _ hτ.ne'
  have hq1 : (q : ℝ) ≤ N / F05.peelingTime (p.scale j) := div_le_div_of_nonneg_right (by exact_mod_cast min_le_right n N) hτ.le
  have k2 : (N : ℝ) / F05.peelingTime (p.scale j) < Λ + 1 := k2
  have hlt := abs_le.1 (l1 (l.symm q))
  rw [l.apply_symm_apply] at hlt
  have hle : l.symm q ≤ (Λ + 2).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by linarith)]; linarith [hlt.1]
  have hd := l2 (l.symm q) hle
  rw [l.apply_symm_apply] at hd
  have co (i : Fin 2) : callerPath (p.finite j ω).2.1 c (p.scale j) q i ≤ |B| + 1 := by
    have h4 := (PiLp.dist_apply_le (callerPath (p.finite j ω).2.1 c (p.scale j) q) (path v (l.symm q)) i).trans hd
    rw [Real.dist_eq, abs_le] at h4
    have h5 := (PiLp.norm_apply_le (path v (l.symm q)) i).trans (hB _ hle)
    rw [Real.norm_eq_abs] at h5
    linarith [h4.2, le_abs_self (path v (l.symm q) i), le_abs_self B]
  rw [P661.callerPath_eq] at co
  cases s with
  | left =>
    have := co 0
    rwa [path_zero hj, hq, Nat.floor_natCast, div_le_iff₀ hP0] at this
  | right =>
    have := co 1
    rwa [path_one hj, hq, Nat.floor_natCast, div_le_iff₀ hP0] at this

/-- A stop at a time before the end. -/
theorem long_of (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {S : ℕ → ℕ} {σ : ℝ≥0}
    (hσ : Tendsto (fun j => (S j : ℝ) / T p j) atTop (𝓝 (σ : ℝ))) (hl : (σ : ℝ) < (life v).toReal) : Long p ω A S := by
  obtain ⟨-, hlen, -⟩ := node_parts H.good.scale hv (H.good.node A) (H.good.life A v hv)
  set e : ℝ := ((life v).toReal - σ) / 3 with he
  have he0 : 0 < e := by rw [he]; linarith
  have e1 : ((e.toNNReal : ℝ≥0) : ℝ) = e := Real.coe_toNNReal _ he0.le
  obtain ⟨δ, hδ, h⟩ := address_firm H.good H.up A (ε := e.toNNReal) (by rw [← NNReal.coe_pos, e1]; exact he0)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, hσ.eventually_lt_const (show (σ : ℝ) < σ + e by linarith), hlen.eventually_const_lt (show (life v).toReal - e < _ by linarith),
    H.good.scale.eventually_gt_atTop 1] with j h1 h2 h3 hP c hc n hn q
  refine h1 (by linarith) c hc n ?_ q
  rw [show requestTrace (p.finite j ω) A = callerTrace (p.finite j ω).2.1 c by simp [requestTrace, hc]] at h3
  have hτ : 0 < F05.peelingTime (p.scale j) := P163.clock_pos hP
  have h2 : (S j : ℝ) / F05.peelingTime (p.scale j) < σ + e := h2
  have h3 : (life v).toReal - e < ((callerTrace (p.finite j ω).2.1 c).length : ℝ) / F05.peelingTime (p.scale j) := h3
  rw [div_lt_iff₀ hτ] at h2
  rw [lt_div_iff₀ hτ] at h3
  have h4 : (n : ℝ) ≤ S j := by exact_mod_cast hn
  rw [e1]
  have h5 : (life v).toReal - e = σ + e + e := by rw [he]; ring
  rw [h5, add_mul] at h3
  linarith

/-- **Callers stopped before the end** are tidy. -/
theorem stop_tidy (H : Calm p ω) (A : S12.Address) {S : ℕ → ℕ} (hS : Long p ω A S) : Tidy p ω (Stops p ω A S) := by
  obtain ⟨s, a, rfl⟩ := exists_side A
  obtain ⟨b, hb⟩ := exists_born H s a
  obtain ⟨m₀, hm, hf, -⟩ := (H.neat s).labels.target a
  obtain ⟨C, hC, hP⟩ := node_top H (sideAddress s a)
  refine (fam_stop H.typ (H.neat s) hb hS).tidy H ⟨2 * C + 2, ?_⟩
  filter_upwards [hP, kin_ev H.typ hb, target_ev H.typ hm hf, here_ev H.typ s a m₀, H.good.scale.eventually_gt_atTop 1]
    with j h1 ⟨c', c₀, q5, _, q7⟩ q8 e4 h2 d ⟨c, z, hc, hz, hd⟩
  subst hd
  have hcc := Option.some.inj (hc.symm.trans q5)
  subst hcc
  obtain ⟨t, t1, -, -⟩ := e4 c hc
  have ht : c.target (p.finite j ω).2.1 = some t := (q8 c hc).trans t1
  have hcv := P964.finite_valid hc
  have hlen : P661.callerSides (p.finite j ω).2.1 c (S j) = z.frame.lengths := by
    rcases before_cases hz with ⟨h0, rfl⟩ | ⟨n, a, h0, ha, rfl⟩
    · rw [h0, sides_zero]; simp [callerSplit, ht, P872.start]
    · rw [h0, sides_succ c ha]
  have k1 := h1 c hc (S j) .left
  have k2 := h1 c hc (S j) .right
  rw [hlen] at k1 k2
  have hr := (pointed_rim (state_valid hcv ht q7.clear q7.lined hz)).1
  have hn : (stopped c z).disk.filling.1 = z.frame.left.length + z.frame.right.length + 2 := by
    rw [← boundary_length]
    change z.pointedDisk.boundary.length = _
    rw [hr]; unfold P1825.core; simp; omega
  rw [hn]
  have k1 : (z.frame.left.length : ℝ) ≤ C * p.scale j := k1
  have k2 : (z.frame.right.length : ℝ) ≤ C * p.scale j := k2
  push_cast
  nlinarith

/-- **Terminals.** -/
theorem terminal_tidy (H : Calm p ω) (hE : Ends p ω m) (hL : Lives p ω) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) : Tidy p ω fun j d => d.fresh = false ∧ terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d := by
  have g := H.good
  have h0 := hl.at hr
  obtain ⟨A, v, hv, hf⟩ := follow g n (h0.mono fun j hj => state_caller hj.2.1)
  set S := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t with hS
  have hlong : Long p ω A S := by
    by_cases ht : t = .start
    · subst ht
      refine long_of H hv (σ := 0) ?_ (by
        rw [NNReal.coe_zero]
        exact ENNReal.toReal_pos (hL A v hv).ne' (g.life A v hv))
      have : (fun j => (S j : ℝ) / T p j) = fun _ => 0 := by
        funext j
        have : S j = 0 := rfl
        rw [this, Nat.cast_zero, zero_div]
      rw [this, NNReal.coe_zero]; exact tendsto_const_nhds
    have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t := by
      refine h0.mono fun j hj => ?_
      have hj := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj
      exact hj.1
    have hle : ∀ᶠ j in atTop, S j ≤ (requestTrace (p.finite j ω) A).length := by
      filter_upwards [h0, hf] with j hj hf
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.2.1
      obtain ⟨c, hc⟩ := state_caller hj.2.1
      rw [← trace_same hf]
      exact state_le hc (show mosaicState (p.finite j ω) n (S j) = some z from hz)
    obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hl.positive hV
    obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node A) (g.life A v hv)
    have hT := T_atTop g.scale
    have hσl : (σ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hσ hlen (by
      filter_upwards [hle, hT.eventually_gt_atTop 0] with j h1 h2
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
    refine long_of H hv hσ (lt_of_le_of_ne hσl fun he => ?_)
    obtain ⟨e1, e2⟩ := hE A v hv
    rcases kσ with ⟨h1, -⟩ | ⟨lo, hi, k, rfl, h1, h2, -⟩ | ⟨h1, -⟩
    · exact ht h1
    · exact e2 lo hi k h1 (h2.symm.trans he)
    · refine h1 ?_
      have : σ = (life v).toNNReal := by
        rw [← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal]; exact he
      rw [this]; exact e1
  refine ((node_tidy H A).or g.scale (stop_tidy H A hlong)).sub ?_
  filter_upwards [hf] with j hf d ⟨hd1, hd⟩
  obtain ⟨c, z, hc, hz, h3⟩ := entry_cases hd
  have hc' := hf ▸ hc
  rcases h3 with ⟨rfl, -⟩ | rfl
  · exact .inl ⟨hd1, hc'⟩
  · refine .inr ⟨c, z, hc', ?_, rfl⟩
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz
    exact hz

/-- **The entries of a block.** -/
theorem block_tidy (H : Calm p ω) (hN : Nice p ω m) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m)
    (hL : Lives p ω) (b : Fin c.blocks) (i : ℕ) : Tidy p ω fun j d => d.fresh = false ∧
      blockEntry c b (p.finite j ω) (p.scale j) m i = some d := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) hN.good hN.dense hN.neutral hl i
  have ht : ∀ r : Fin (compiledLayout c b).terminals.length, Tidy p ω fun j d => d.fresh = false ∧ ∃ q,
      (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[(compiledLayout c b).terminals[r]]? = some q ∧
      terminalEntry (p.finite j ω) q = some d := fun r => by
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
    refine (terminal_tidy H hN.ends hL hl h2).sub (.of_forall fun j d ⟨h3, q, hq, hd⟩ => ⟨h3, ?_⟩)
    obtain rfl := Option.some.inj ((piece_get h2).symm.trans hq)
    exact hd
  have hs : ∀ r : Fin (compiledLayout c b).sweeps.length, Tidy p ω fun j d => d.fresh = false ∧ ∃ q k,
      pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) (compiledLayout c b).sweeps[r] = some q ∧
      sweepEntry (p.finite j ω) q k = some d ∧ η * p.scale j ≤ d.disk.filling.1 := fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine Tidy.empty.sub (.of_forall fun j d ⟨_, q, k, hq, _⟩ => ?_)
      rw [h] at hq; cases hq
    · obtain ⟨a₀, v, S⟩ := swept_of hN.good hl h1
      obtain ⟨F, hF⟩ := H21.sweep_same hN.good S i hη []
      refine (nodes_tidy H F).sub (hF.mono fun j h3 d ⟨h4, q, k, hq, hd, hper⟩ => ⟨h4, ?_⟩)
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      obtain ⟨A, hA, -, h5⟩ := h3 k d hd hper d rfl
      exact ⟨A, hA, h5⟩
  refine ((Tidy.union hN.good.scale ht).or hN.good.scale (Tidy.union hN.good.scale hs)).sub ?_
  filter_upwards [hbig] with j hbig d ⟨hf, hd⟩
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
    exact .inl ⟨r, hf, q, hq, hd⟩
  · rw [hrr] at hd hbig
    have h1 : (compiledLayout c b).sweeps[r.val]? = some (compiledLayout c b).sweeps[r] :=
      List.getElem?_eq_getElem r.isLt
    simp only [ite_true, h1, Option.bind_eq_bind, Option.bind_some] at hd
    obtain ⟨q, hq, hd⟩ := Option.bind_eq_some_iff.1 hd
    refine .inr ⟨r, hf, q, k, hq, hd, (hbig rfl).trans (le_of_eq ?_)⟩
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

end CriticalFK.P1879
