import CriticalFK.P1997Halt
import CriticalFK.P1997Outline

/-! P1997: at almost every chart the finite maps form a run (`Ready`); from it the statement about the entries of terminals (`StoppedAt`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P1153 P1374 P2036 P1771 P1694 P1696 P1996
open P598 (nodeAt kid)
open P594 (perimOf)
open P560 (Run TermIndex)

/-- What is known at a chart: the facts of the tree, and a run which ends in the cut of the surface. -/
structure Ready {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks) (C : ChartCut c) (N : ℕ) : Prop where
  sane : Sane (surfaceInput x z.1)
  track : P1819.Track c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (x.primary.limit z.1).tree z.2
  run : Run c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) (surfaceInput x z.1).1 C

theorem ready_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω} (hb : IsSurfaceBlocks κ x T F L) {c : FiniteChartCode} (hc : c.Separable) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∃ N, Ready x c z (L.cut c z) N := by
  have hp := P599.marked_of_surface κ x hb.1
  have X := (P1468.kind_ae h1 h3 hp).1
  have := X.prob
  have := P599.Cut.markLaw_sfinite
  obtain ⟨B, -, hg, hB⟩ := P1469.good_set h1 h3 hp
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent x.primary c bound) := measurableSet_setOfPred.2
    (P1819.ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable x.primary c bound j (X.finite j)))
  have hR : ∀ᵐ z ∂limitChartMeasure x.primary c bound, Sane (surfaceInput x z.1) :=
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (sane_ae h1 h3 hb.1))
  filter_upwards [P1469.whole_ae h1 h3 hp hc hg hB bound, (ae_allCharts x.primary c _).1 (P1772.cut_limit h1 h3 hb hc) bound, hR, ae_restrict_mem hS]
    with z a1 a2 a3 hz
  obtain ⟨w, hw⟩ := a1 hz
  obtain ⟨N, r1, r2⟩ := P1772.late_run (hw.strong hg X.scale) a2
  exact ⟨N, a3, r1, r2⟩

section
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {c : FiniteChartCode} {z : Ω × MosaicMarks} {C : ChartCut c} {N : ℕ} {b : Fin c.blocks} {l : ℕ → Spot}

theorem StopsAt.shift {n : S12.Address} {s : MosaicTime} {a : S12.Address} {τ : ℝ≥0} (h : StopsAt x c z n s a τ) (N : ℕ) :
    (∀ᶠ j in atTop, mosaicCaller (x.primary.finite (j + N) z.1) n = finiteCaller (x.primary.finite (j + N) z.1) a) ∧
      Tendsto (fun j => (stp c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) n s j : ℝ) / F05.peelingTime (x.primary.scale (j + N))) atTop (𝓝 (τ : ℝ)) :=
  ⟨(tendsto_add_atTop_nat N).eventually h.1, h.2.comp (tendsto_add_atTop_nat N)⟩

theorem idx_get {A : Type*} [DecidableEq A] {L : List A} {a : A} (h : a ∈ L) : L[L.idxOf a]? = some a := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 h), List.getElem_idxOf]

/-- **Entries of terminals.** -/
theorem stopped_ready (R : Ready x c z C N) (H : Placed x c b z l) {i k : ℕ} (hk : terminalAt c b i = some k) :
    kindAt c b k = some 6 ∧ Stopped (surfaceInput x z.1) (l k) (C.2.1 (some b) i) (C.2.2 (some b) i) := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hk
  have hmem := List.mem_of_getElem? hr
  obtain ⟨⟨g, g1, g2⟩, h1⟩ := P1118.terminal_group (R.run.real 0) (P1118.layout_terminal hmem)
  have hgr : r ∈ c.groups.getD b.val [] := by rw [List.getD_eq_getElem?_getD, g1]; exact g2
  have hidx := idx_get hgr
  unfold retainedTerminal at h1
  split at h1
  swap
  · cases h1
  rename_i n s hq
  have e1 : (c.groups.getD b.val [])[(c.groups.getD b.val []).idxOf r]? = some r := hidx
  refine ⟨by unfold kindAt P1823.pieceRequest; rw [e1]; simp only [Option.bind_some, hq, Option.map_some, requestKind], ?_⟩
  obtain ⟨⟨h2, -⟩, h3, h4, -⟩ := H.terminal _ r n s e1 hq
  set sp := l ((c.groups.getD b.val []).idxOf r) with hsp
  obtain ⟨t1, t2⟩ := h3.shift N
  have S := R.sane
  have K : Ctx c (fun j => x.primary.scale (j + N)) (fun j => x.primary.finite (j + N) z.1) (fun _ => z.2) (surfaceInput x z.1).1 C r n s sp.1 (nd (surfaceInput x z.1) sp.1) :=
    ⟨R.run, S.proper, hq, S.facts.tree.node _, t1⟩
  have hb : TermIndex c (some b) i := (List.getElem?_eq_some_iff.1 hr).1
  by_cases hf : s = .start ∧ P560.sourceOf ((surfaceInput x z.1).1 sp.1) ≠ 0
  · obtain ⟨q1, q2⟩ := fresh_entry K (fun x P m => term_block b hr hq x P m) (fun x P m => sign_block b hr hq x P m) hf.1 hf.2
    have h0 : sp.2.1 = 0 := by
      have h5 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (sp.2.1 : ℝ)) := t2.congr fun j => by
        rw [hf.1]; simp [stp, requestStep]
      have := tendsto_nhds_unique h5 tendsto_const_nhds
      exact_mod_cast this
    refine ⟨_, S.facts.node_at _, .inl ⟨h0, by rw [source_eq _ S.facts]; exact hf.2, q1, fun e => ?_⟩⟩
    rw [q2]; exact congrArg named (congrFun (subtree_below sp.1 (surfaceInput x z.1).1) e)
  · obtain ⟨θ, Q⟩ := site_of K hb (fun x P m => term_block b hr hq x P m) hf
    have h0 : θ = sp.2.1 := NNReal.eq (tendsto_nhds_unique Q.time (t2.mono_left V_le))
    subst h0
    refine stopped_site (u := sp.2.2) S Q (fun h => hf ⟨?_, h.2⟩) (fun x P m => sign_block b hr hq x P m)
    by_contra hs
    exact absurd h.1 (h4 hs).ne'
end

theorem StoppedAt_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : StoppedAt := by
  intro κ Ω _ x T F L hb c hc
  filter_upwards [ready_ae h1 h3 hb hc] with z ⟨N, R⟩ b l H i k hk using stopped_ready R H hk

theorem TidyAe_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : TidyAe :=
  fun _ _ _ _ hx => (sane_ae h1 h3 hx).mono fun _ h => h.tidy

end CriticalFK.P1997
