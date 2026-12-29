import CriticalFK.P1879Tidy
import CriticalFK.P1878

/-! P1882: all entries of a block which continue a list are `Trim` (windows of a macroscopic size and many labels): a terminal is a primary caller or a stopped one, stopped strictly
before the end of its route; an entry of a sweep is large, so it is a primary caller at one of finitely many addresses. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1882
open I01 S48 P1153 P1160 P1291 P1311 P1665 P1878 P1879

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {c : FiniteChartCode}

/-- Entries of a piece of a mosaic, or of a block, which continue a list. -/
abbrev Olds (E : Coll p ω) : Coll p ω := fun j d => d.fresh = false ∧ E j d

/-- Windows of a macroscopic size, and many labels (`P1879.Tidy` without the bound on the perimeter). -/
structure Trim (p : PrimaryData Ω) (ω : Ω) (E : Coll p ω) : Prop where
  wide : ∀ m, ∃ n : ℕ, ∀ᶠ j in atTop, ∀ d, E j d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary →
    Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t
  many : ∀ K, ∃ N : ℕ, ∀ᶠ j in atTop, ∀ d, E j d →
    K ≤ ((Finset.range N).filter fun m => ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary).card

theorem trim_of {E : Coll p ω} (h : Tidy p ω E) : Trim p ω E := ⟨h.wide, h.many⟩

theorem Trim.sub {E E' : Coll p ω} (h : Trim p ω E) (hs : ∀ᶠ j in atTop, ∀ d, E' j d → E j d) : Trim p ω E' where
  wide m := by obtain ⟨n, hn⟩ := h.wide m; exact ⟨n, by filter_upwards [hn, hs] with j h1 h2 d hd using h1 d (h2 d hd)⟩
  many K := by obtain ⟨n, hn⟩ := h.many K; exact ⟨n, by filter_upwards [hn, hs] with j h1 h2 d hd using h1 d (h2 d hd)⟩

theorem Trim.union {ι : Type*} [Finite ι] (hP : Tendsto p.scale atTop atTop) {E : ι → Coll p ω} (h : ∀ r, Trim p ω (E r)) :
    Trim p ω fun j d => ∃ r, E r j d where
  wide m := by
    obtain ⟨n, hn⟩ := P1879.common (Q := fun r n j => ∀ d, E r j d → ∀ t, d.targetAt (p.finite j ω).2.1 m = some t → t ∈ d.disk.boundary →
      Wide (p.scale j / ((n : ℝ) + 1)) d.originalRim d.disk.boundary t)
      (fun r n n' j h0 h1 h2 d hd t ht hb => (h2 d hd t ht hb).mono (scale_le h0.le h1)) hP fun r => (h r).wide m
    exact ⟨n, hn.mono fun j hj d ⟨r, hd⟩ => hj r d hd⟩
  many K := by
    obtain ⟨n, hn⟩ := P1879.common (Q := fun r n j => ∀ d, E r j d →
      K ≤ ((Finset.range n).filter fun m => ∃ t, d.targetAt (p.finite j ω).2.1 m = some t ∧ t ∈ d.disk.boundary).card)
      (fun r n n' j h0 h1 h2 d hd => (h2 d hd).trans (many_mono h1)) hP fun r => (h r).many K
    exact ⟨n, hn.mono fun j hj d ⟨r, hd⟩ => hj r d hd⟩

theorem Trim.or (hP : Tendsto p.scale atTop atTop) {E E' : Coll p ω} (h : Trim p ω E) (h' : Trim p ω E') : Trim p ω fun j d => E j d ∨ E' j d := by
  refine (Trim.union (E := fun r : Bool => cond r E E') hP fun r => by cases r <;> assumption).sub (.of_forall fun j d hd => ?_)
  rcases hd with hd | hd
  exacts [⟨true, hd⟩, ⟨false, hd⟩]

/-- **Stopped callers.** -/
theorem stop_tidy (U : Sound p ω m) (H : Calm p ω) {A : S12.Address} {v} (hv : (p.limit ω).tree A = .inr v) {S : ℕ → ℕ} {σ : ℝ}
    (hS : Tendsto (fun j => (S j : ℝ) / P1153.T p j) atTop (𝓝 σ)) (hσ : σ < (life v).toReal) :
    Trim p ω (Stops p ω A S) := by
  set ε : ℝ≥0 := (((life v).toReal - σ) / 2).toNNReal with hε
  have e : (ε : ℝ) = ((life v).toReal - σ) / 2 := Real.coe_toNNReal _ (by linarith)
  have hε0 : 0 < ε := by rw [← NNReal.coe_pos, e]; linarith
  obtain ⟨δ, hδ, h1⟩ := steps_ev U.typ U.hold hv hε0
  have hL : Long p ω A S := by
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h1, room U.typ hv hS (θ := ε) (by rw [e]; linarith)] with j h1 h2 c hc n hn q
    have hn' : (n : ℝ) ≤ S j := by exact_mod_cast hn
    have := h2 c hc
    exact h1 c hc n (by linarith) q
  obtain ⟨s, a, rfl⟩ := P1691.exists_side A
  obtain ⟨b, hb⟩ := exists_born H s a
  have F := fam_stop U.typ (H.neat s) hb hL
  exact ⟨F.wide U.typ, F.many U.typ (H.neat s)⟩

/-- **Entries of a terminal.** -/
theorem terminal_tidy (U : Sound p ω m) (H : Calm p ω) {h : ℕ} (hl : Legal p ω m h) {i : ℕ} {n t}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) : Trim p ω (Olds fun j d => terminalEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.terminal n t)) = some d) := by
  have g := U.good
  have h0 := hl.at hr
  obtain ⟨A, v, hv, hf⟩ := follow g n (h0.mono fun j hj => P1311.state_caller hj.2.1)
  have hlife : 0 < (life v).toReal := by
    obtain ⟨v', hv', hg⟩ := P964.present U.typ.conv.good A
    cases Sum.inr.inj (hv.symm.trans hv')
    exact ENNReal.toReal_pos hg.life_pos.ne' hg.life_top
  set S := fun j => requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n t with hS
  -- the stop has a time strictly before the end (as in `P1878.terminal_cert`)
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ≥0, Tendsto (fun j => (S j : ℝ) / P1153.T p j) atTop (𝓝 σ) ∧ (σ : ℝ) < (life v).toReal := by
    by_cases ht : t = .start
    · subst ht
      refine ⟨0, ?_, hlife⟩
      have : ∀ j, S j = 0 := fun j => rfl
      simp [this]
    have hV : ∀ᶠ j in atTop, ValidTime (p.finite j ω) (p.scale j) (mosaicRequests h) m n t ∧ 0 < S j := by
      refine h0.mono fun j hj => ?_
      have hj := hj.2.2.2
      rw [P562.readMosaicPiece_request] at hj
      exact ⟨hj.1, hj.2 ht⟩
    have hle : ∀ᶠ j in atTop, S j ≤ (requestTrace (p.finite j ω) A).length := by
      filter_upwards [h0, hf] with j hj hf
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 hj.2.2.1
      obtain ⟨c, hc⟩ := P1311.state_caller hj.2.1
      rw [← P1311.trace_same hf]
      exact state_le hc (show mosaicState (p.finite j ω) n (S j) = some z from hz)
    obtain ⟨σ, hσ, kσ⟩ := placed_of g hv hf hl.positive (hV.mono fun j h => h.1)
    obtain ⟨-, hlen, -⟩ := node_parts g.scale hv (g.node A) (g.life A v hv)
    have hσl : (σ : ℝ) ≤ (life v).toReal := le_of_tendsto_of_tendsto hσ hlen (by
      filter_upwards [hle, (T_atTop g.scale).eventually_gt_atTop 0] with j h1 h2
      exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2.le)
    refine ⟨σ, hσ, lt_of_le_of_ne hσl fun he => ?_⟩
    obtain ⟨e1, e2⟩ := U.ends A v hv
    rcases kσ with ⟨h1, -⟩ | ⟨lo, hi, k, rfl, h1, h2, -⟩ | ⟨h1, -⟩
    · exact ht h1
    · exact e2 lo hi k h1 (h2.symm.trans he)
    · refine h1 ?_
      have : σ = (life v).toNNReal := by
        rw [← NNReal.coe_inj, ENNReal.coe_toNNReal_eq_toReal]; exact he
      rw [this]; exact e1
  refine ((trim_of (node_tidy H A)).or U.typ.base.scale (stop_tidy U H hv hσ hσ')).sub ?_
  filter_upwards [hf] with j hf d ⟨hd1, hd2⟩
  obtain ⟨c, z, hc, hz, h5⟩ := entry_cases hd2
  rcases h5 with ⟨rfl, -⟩ | rfl
  · exact .inl ⟨hd1, hf ▸ hc⟩
  · refine .inr ⟨c, z, hf ▸ hc, ?_, rfl⟩
    rw [P874.requestState_eq hc, P874.requestTrace_eq hc] at hz; exact hz

/-- **Entries of a sweep** with large perimeter. -/
theorem sweep_tidy (U : Sound p ω m) (H : Calm p ω) {h : ℕ} {n A : S12.Address} {v t u} (S : Swept p ω m h n A v t u) (i : ℕ) {η : ℝ}
    (hη : 0 < η) : Trim p ω (Olds fun j d => (∃ k, sweepEntry (p.finite j ω)
        (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i (.sweep n t u)) k = some d) ∧ η * p.scale j ≤ d.disk.filling.1) := by
  obtain ⟨B, hB⟩ := kids_bounded U.good S.node hη
  refine (trim_of (nodes_tidy H ((Finset.range (B + 1)).image fun i => P873.child A i))).sub ?_
  filter_upwards [hB, S.name] with j hB hf d ⟨hd1, ⟨k, hd⟩, hper⟩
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
  exact ⟨hd1, _, Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩, h4⟩

/-- **Entries of a block.** -/
theorem block_trim (U : Sound p ω m) (H : Calm p ω) (hr : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) (b : Fin c.blocks) (i : ℕ) :
    Trim p ω (Olds fun j d => blockEntry c b (p.finite j ω) (p.scale j) m i = some d) := by
  have hl : Legal p ω m c.key.requests := hr.mono fun j hj => hj.1.2.1
  have hP := U.typ.base.scale
  obtain ⟨η, hη, hbig⟩ := rank_big (b := b) U.good U.dense U.neutral hl i
  have ht : Trim p ω fun j d => ∃ r : Fin (compiledLayout c b).terminals.length, d.fresh = false ∧ ∃ q,
      (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m)[(compiledLayout c b).terminals[r]]? = some q ∧
      terminalEntry (p.finite j ω) q = some d := Trim.union hP fun r => by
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
    refine (terminal_tidy U H hl h2).sub (.of_forall fun j d ⟨h3, q, hq, hd⟩ => ⟨h3, ?_⟩)
    obtain rfl := Option.some.inj ((piece_get h2).symm.trans hq)
    exact hd
  have hs : Trim p ω fun j d => ∃ r : Fin (compiledLayout c b).sweeps.length, d.fresh = false ∧ ∃ q k,
      pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) (compiledLayout c b).sweeps[r] = some q ∧
      sweepEntry (p.finite j ω) q k = some d ∧ η * p.scale j ≤ d.disk.filling.1 := Trim.union hP fun r => by
    rcases sweep_request c.key.requests (compiledLayout c b).sweeps[r] with h | ⟨i, n, t, u, h1, h2⟩
    · refine (trim_of Tidy.empty).sub (.of_forall fun j d ⟨_, q, k, hq, _⟩ => ?_)
      rw [h] at hq; cases hq
    · obtain ⟨A, v, S⟩ := swept_of U.good hl h1
      refine (sweep_tidy U H S i hη).sub (.of_forall fun j d ⟨h3, q, k, hq, hd, hper⟩ => ⟨h3, ⟨k, ?_⟩, hper⟩)
      obtain rfl := Option.some.inj ((h2 _ _ _).symm.trans hq)
      exact hd
  refine (ht.or hP hs).sub ?_
  filter_upwards [hbig] with j hbig d ⟨hf, hd⟩
  replace hd : blockEntry c b (p.finite j ω) (p.scale j) m i = some d := hd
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
    refine .inr ⟨r, hf, q, k.val, hq, hd, (hbig rfl).trans (le_of_eq ?_)⟩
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
    exact congrArg (fun D : S08.Filling => (D.1 : ℝ)) (key _ k.val k.isLt hw he)

end CriticalFK.P1882
