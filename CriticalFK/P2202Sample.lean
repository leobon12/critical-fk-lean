import CriticalFK.P2025Defs
import CriticalFK.P1345Consume
import CriticalFK.P1694Slots
import CriticalFK.P1696Flags
import CriticalFK.P2079Term

/-! P2202: one surface. A terminal of a block, at one size (`sample`): its entry is there, and either the disk is untouched and fresh, then its one interface is the rim of the entry, or the entry is a stopped caller, then its two
interfaces are the sides of a frame whose rim (from the active slot) is the rim of the entry. In the limit (`shape_ae`) the mode of the entry tells the cases apart, and the lengths of the sides over the scale tend to the first point of
the path at the root of the tree. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2202
open I01 S08 P560 P656 P701 P1624 P2025

/-- **One size.** -/
theorem sample {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m) (hx : x.2.2.2 = false) {b : Fin c.blocks} {ι i : ℕ} (hi : (compiledLayout c b).terminals[ι]? = some i)
    (ht : ∀ d, cutEntry c x P m (some b) ι = some d → ∃ u, d.target x.2.1 = some u) : ∃ d, cutEntry c x P m (some b) ι = some d ∧
      ((d.fresh = true ∧ chartInterface x P c.key.requests m (i,false,0) = d.disk.boundary.zipIdx ∧ chartInterface x P c.key.requests m (i,false,1) = []) ∨
        (d.fresh = false ∧ ∃ f : SlotFrame, d.disk.boundary.zipIdx = (frameRim f).zipIdx ∧ chartInterface x P c.key.requests m (i,false,0) = (f.active :: f.left.reverse ++ [f.target]).zipIdx ∧
          chartInterface x P c.key.requests m (i,false,1) = sideLabels f .right ∧ S48.callerSplit x.2.1 d = f.lengths)) := by
  obtain ⟨-, h1⟩ := P1118.terminal_group hR (P1118.layout_terminal (List.mem_of_getElem? hi))
  obtain ⟨n, t, hr⟩ : ∃ n t, (mosaicRequests c.key.requests)[i]? = some (.terminal n t) := by
    unfold retainedTerminal at h1
    split at h1
    · next n t h => exact ⟨n, t, h⟩
    · cases h1
  have he : cutEntry c x P m (some b) ι = terminalEntry x (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal n t)) := P2079.block_terminal hi hr
  have hV := hR.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at (x := x) (P := P) (m := m) hr))
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  have hw : mosaicState x n (requestStep x P (mosaicRequests c.key.requests) m n t) = some w := hw
  obtain ⟨ca, hca⟩ := P1118.caller_of_state hw
  have r := fun k => P1345.read_terminal (P := P) (m := m) hr k hw
  rw [hca] at r
  simp only [Option.map_some, Option.getD_some] at r
  have hd : terminalEntry x (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal n t)) = if requestStep x P (mosaicRequests c.key.requests) m n t = 0 ∧ ca.fresh = true then some ca else
      some (P1291.stopped (x := x.2.1) ca w) := by
    have q1 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal n t)).after = some w := hw
    have q2 : mosaicCaller x (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal n t)).request.address = some ca := hca
    have q3 : (readMosaicPiece x P (mosaicRequests c.key.requests) m i (.terminal n t)).last = requestStep x P (mosaicRequests c.key.requests) m n t := rfl
    unfold terminalEntry MosaicPiece.terminalCell
    rw [q1, q2, q3]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.getD_some]
    split_ifs <;> rfl
  by_cases h0 : requestStep x P (mosaicRequests c.key.requests) m n t = 0 ∧ ca.fresh = true
  · rw [ite_eq_left h0] at hd
    simp only [ite_eq_left h0] at r
    refine ⟨ca, he.trans hd, .inl ⟨h0.2, ?_, r 1⟩⟩
    rw [h0.1, P874.requestState_zero hca] at hw
    rw [r 0, ← Option.some.inj hw]; rfl
  · rw [ite_eq_right h0] at hd
    simp only [ite_eq_right h0] at r
    refine ⟨_, he.trans hd, .inr ⟨rfl, w.frame, ?_, r 0, r 1, ?_⟩⟩
    all_goals
      obtain ⟨u, hu⟩ := ht _ (he.trans hd)
      have hc := (P1291.mosaic_good hx hca).1
      have hz : P872.before (P872.start x.2.1 ca) (callerTrace x.2.1 ca) (requestStep x P (mosaicRequests c.key.requests) m n t) = some w := by
        rw [P874.requestState_eq hca, P874.requestTrace_eq hca] at hw; exact hw
    · change w.pointedDisk.boundary.zipIdx = _
      rw [(P1694.pointed_rim (P1291.stopped_target hc hz hu).2.1).1]
    · exact (P1291.stopped_trace hc hz hu).2

/-- At the size j the interfaces of the terminal i are the sides of the frame f, whose rim is the rim of the entry ι. -/
def Sides {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (b : Fin c.blocks) (z : Ω × MosaicMarks) (ι i j : ℕ) (f : SlotFrame) : Prop :=
  entryFace x ⟨c,b⟩ z ι j = (frameRim f).zipIdx ∧ face x c z (i,false,0) j = (f.active :: f.left.reverse ++ [f.target]).zipIdx ∧ face x c z (i,false,1) j = sideLabels f .right ∧
    nodePath ((finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) ι []) 0 = WithLp.toLp 2 ![(f.left.length : ℝ) / x.primary.scale j, (f.right.length : ℝ) / x.primary.scale j]

/-- What the terminals of a block consume. -/
def Shape : SurfaceStatement := fun x L c b s => Tendsto x.primary.scale atTop atTop ∧
  (∀ i ∈ c.groups.getD b.val [], HasKind c IsTerminal i → SlotRowQuery.terminal i ∈ c.rows[b]) ∧ (∀ i, SlotRowQuery.terminal i ∈ c.rows[b] → i ∈ c.groups.getD b.val []) ∧
  ∀ ι i, (compiledLayout c b).terminals[ι]? = some i →
    (((entryData c b (L.cut c s)).2.1 ι).1 = true ∧ (∀ᶠ j in atTop, face x c s (i,false,0) j = entryFace x ⟨c,b⟩ s ι j) ∧ ∀ᶠ j in atTop, face x c s (i,false,1) j = []) ∨
    (((entryData c b (L.cut c s)).2.1 ι).1 = false ∧ ∃ f : ℕ → SlotFrame, (∀ᶠ j in atTop, entryFace x ⟨c,b⟩ s ι j = (frameRim (f j)).zipIdx) ∧
      (∀ᶠ j in atTop, face x c s (i,false,0) j = ((f j).active :: (f j).left.reverse ++ [(f j).target]).zipIdx) ∧ (∀ᶠ j in atTop, face x c s (i,false,1) j = sideLabels (f j) .right) ∧
      Tendsto (fun j => ((f j).left.length : ℝ) / x.primary.scale j) atTop (𝓝 (nodePath (trees L c b s ι []) 0 0)) ∧
      Tendsto (fun j => ((f j).right.length : ℝ) / x.primary.scale j) atTop (𝓝 (nodePath (trees L c b s ι []) 0 1)))

theorem normal_path (e : EntryMode) (T : S12.PrimaryInput) (a) : nodePath (normalTree e T a) = nodePath (T a) := by
  unfold normalTree
  cases T a with
  | inl u => rfl
  | inr v => dsimp only; split_ifs <;> rfl

theorem normal_fresh (e : EntryMode) : (normalMode e).1 = e.1 := by unfold normalMode; split_ifs <;> rfl

theorem mode_fresh {k : ℕ} (x : FiniteSample k) (d : FanCaller (ST1.representative x.1.1)) : (callerMode x d).1 = d.fresh := by
  unfold callerMode
  split_ifs with h
  · exact h.symm
  · exact (Bool.eq_false_iff.2 h).symm

theorem shape_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : OnSurfaces Shape := by
  intro κ Ω _ x T F L hb c hc _
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, ae_restrict_mem hS]
    with z a1 a2 hz b
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, g, h⟩ := P1772.late_run (hw.strong hg X.scale) a2
  refine ⟨X.scale, fun i hi ⟨r, hr, a, u, e⟩ => ?_, fun i hi => ?_, fun ι i hi => ?_⟩
  · rw [rows_eq (h.real 0) b, List.mem_dedup, List.mem_append]
    refine .inl (List.mem_flatMap.2 ⟨i, hi, ?_⟩)
    subst e
    unfold pieceRows retainedTerminal
    simp [hr]
  · obtain ⟨⟨g', hg', hi'⟩, -⟩ := P1118.terminal_group (h.real 0) hi
    rw [List.getD_eq_getElem?_getD, hg']; exact hi'
  -- the shape at all late sizes
  obtain ⟨δ, hδ, hlong⟩ := h.long
  have key : ∀ᶠ j in atTop, ∃ d, cutEntry c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 (some b) ι = some d ∧ _ :=
    hlong.mono fun j hj => sample (h.real j) (P1696.Run.bit h j) hi fun d hd => by
      have h5 := hj.2 (some b) ι (List.getElem?_eq_some_iff.1 hi).1
      cases ht : d.target (x.primary.finite (j + N) z.1).2.1 with
      | some u => exact ⟨u, rfl⟩
      | none =>
        exfalso
        have h6 : rootDuration ((finiteChartCut c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2).2.2 (some b) ι) = 0 := by
          simp only [finiteChartCut, hd, Option.map_some, Option.getD_some]
          change ENNReal.ofReal (((callerTrace (x.primary.finite (j + N) z.1).2.1 d).length : ℝ) / _) = 0
          simp [callerTrace, ht]
        rw [h6] at h5
        exact absurd (ENNReal.ofReal_pos.2 hδ) (not_lt.2 h5)
  -- the mode settles
  have hmode : ∀ᶠ j in atTop, ((finiteChartCut c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2).2.1 (some b) ι).1 = ((L.cut c z).2.1 (some b) ι).1 := by
    have h5 := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 h.cut.snd_nhds.fst_nhds (some b)) ι
    exact (h5.fst_nhds).eventually (isOpen_discrete {((L.cut c z).2.1 (some b) ι).1} |>.mem_nhds rfl)
  have hfr : ((entryData c b (L.cut c z)).2.1 ι).1 = ((L.cut c z).2.1 (some b) ι).1 := normal_fresh _
  have fresh : ∀ {j d}, cutEntry c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 (some b) ι = some d →
      ((finiteChartCut c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2).2.1 (some b) ι).1 = d.fresh := by
    intro j d hd
    simp only [finiteChartCut, hd, Option.map_some, Option.getD_some, signedMode, mode_fresh]
  have ent : ∀ {j d}, cutEntry c (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 (some b) ι = some d → entryFace x ⟨c,b⟩ z ι (j + N) = d.disk.boundary.zipIdx := by
    intro j d hd
    have hd : blockEntry c b (x.primary.finite (j + N) z.1) (x.primary.scale (j + N)) z.2 ι = some d := hd
    simp only [entryFace, hd, Option.map_some, Option.getD_some]
  have back : ∀ {q : ℕ → Prop}, (∀ᶠ j in atTop, q (j + N)) → ∀ᶠ j in atTop, q j := fun {q} hq => by rwa [← map_add_atTop_eq_nat N, eventually_map]
  rw [hfr]
  cases hm : ((L.cut c z).2.1 (some b) ι).1 with
  | true =>
    refine .inl ⟨rfl, back ?_, back ?_⟩
    all_goals
      filter_upwards [key, hmode] with j ⟨d, hd, q⟩ e
      rw [fresh hd, hm] at e
      rcases q with q | q
      · first | exact q.2.2 | exact q.2.1.trans (ent hd).symm
      · rw [q.1] at e; cases e
  | false =>
    have key' : ∀ᶠ j in atTop, ∃ f, Sides x c b z ι i (j + N) f := by
      filter_upwards [key, hmode] with j ⟨d, hd, q⟩ e
      rw [fresh hd, hm] at e
      rcases q with q | ⟨-, f, q1, q2, q3, q4⟩
      · rw [q.1] at e; cases e
      · refine ⟨f, (ent hd).trans q1, q2, q3, ?_⟩
        simp only [finiteChartCut, hd, Option.map_some, Option.getD_some]
        change callerPath _ d _ 0 = _
        rw [P1557.path_zero, q4]; rfl
    have : Nonempty SlotFrame := ⟨⟨0,0,[],[]⟩⟩
    obtain ⟨f, hf⟩ := (back (q := fun j => ∃ f, Sides x c b z ι i j f) key').choice
    have hT : nodePath (trees L c b z ι []) = nodePath ((L.cut c z).2.2 (some b) ι []) := normal_path _ _ _
    have cont : Continuous fun n : Unit ⊕ S12.PrimaryNode => nodePath n 0 := P1295.continuous_eval_zero.comp P1771.nodePath_continuous
    have lim : Tendsto (fun j => nodePath ((finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) ι []) 0) atTop (𝓝 (nodePath (trees L c b z ι []) 0)) := by
      rw [hT]
      exact (cont.tendsto _).comp (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 a2.snd_nhds.snd_nhds (some b)) ι) [])
    refine .inr ⟨rfl, f, hf.mono fun j q => q.1, hf.mono fun j q => q.2.1, hf.mono fun j q => q.2.2.1, ?_, ?_⟩
    · refine (((PiLp.continuous_apply 2 _ 0).tendsto _).comp lim).congr' (hf.mono fun j q => ?_)
      simp only [Function.comp_apply, q.2.2.2]; rfl
    · refine (((PiLp.continuous_apply 2 _ 1).tendsto _).comp lim).congr' (hf.mono fun j q => ?_)
      simp only [Function.comp_apply, q.2.2.2]; rfl

end CriticalFK.P2202
