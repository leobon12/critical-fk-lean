import CriticalFK.P1692Seeds
import CriticalFK.P1692Parts

/-! P1692: `P560.Gap3`. Sources of new disks stay away from zero, up to small mass; sweeps and the continuations of terminals
of a chart have positive durations from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1692
open S08 I01 P1153 P1374 P1160

/-- Finitely many positive bounds have a common one. -/
theorem uniform {A : Type*} (S : Finset A) (Q : A → ℝ → ℕ → Prop) (hQ : ∀ a δ δ' j, δ' ≤ δ → Q a δ j → Q a δ' j)
    (h : ∀ a ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, Q a δ j) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ a ∈ S, Q a δ j := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a S _ ih =>
    obtain ⟨δ, h1, h2⟩ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    obtain ⟨δ', h1', h2'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min δ δ', lt_min h1 h1', ?_⟩
    filter_upwards [h2, h2'] with j h3 h4 b hb
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hQ _ _ _ _ (min_le_right _ _) h4
    · exact hQ _ _ _ _ (min_le_left _ _) (h3 b hb)

/-- The entry of a terminal index is the entry of a terminal piece. -/
theorem terminal_entry {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hR : c.Realized x P m)
    {b : Option (Fin c.blocks)} {i : ℕ} (h : P560.TermIndex c b i) :
    ∃ r n t, (mosaicRequests c.key.requests)[r]? = some (.terminal n t) ∧
      cutEntry c x P m b i = terminalEntry x (readMosaicPiece x P (mosaicRequests c.key.requests) m r (.terminal n t)) := by
  cases b with
  | none =>
    obtain ⟨h1, h2, n, t, h3⟩ := h
    refine ⟨_, n, t, h3, ?_⟩
    have hno : ¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g := fun ⟨g, hg, hi⟩ => h2 g hg hi
    change nuisanceEntry c x P m i = _
    unfold nuisanceEntry
    simp only [ite_eq_right hno, P1159.piece_at h3, Option.bind_eq_bind, Option.bind_some, P562.readMosaicPiece_request, h1, ite_true]
  | some b =>
    have hi : i < (compiledLayout c b).terminals.length := h
    obtain ⟨-, h1⟩ := P1118.terminal_group hR (P1118.layout_terminal (List.getElem_mem hi))
    set r := (compiledLayout c b).terminals[i] with hr
    obtain ⟨n, t, h2⟩ : ∃ n t, (mosaicRequests c.key.requests)[r]? = some (.terminal n t) := by
      unfold retainedTerminal at h1
      split at h1
      · next n t h => exact ⟨n, t, h⟩
      · cases h1
    refine ⟨r, n, t, h2, ?_⟩
    have hget : (blockDisks (actualBlockAtom c b x P m))[i]? = some ((actualBlockAtom c b x P m).2 ⟨i, hi⟩, (false, i, 0)) := by
      unfold blockDisks
      rw [List.getElem?_append_left (by rw [List.length_ofFn]; exact hi), List.getElem?_ofFn, dite_eq_left hi]
    have hlen := (List.getElem?_eq_some_iff.1 hget).1
    change blockEntry c b x P m i = _
    unfold blockEntry
    rw [ite_eq_right (not_le.2 hlen)]
    simp only [blockDiskAt, hget, Option.getD_some, Bool.false_eq_true, ite_false, List.getElem?_eq_getElem hi, ← hr, Option.bind_eq_bind,
      Option.bind_some, P1159.piece_at h2]

/-- **Long parts** at a good sample. -/
theorem long_parts (hC : P1163.Continuation) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} (g : Base p ω)
    (hG : ∀ A, Good (val (p.limit ω) A)) (hm : Quiet (p.limit ω) m) (hw : ∀ j, palmWeight (p.scale j) (p.finite j ω) ≠ 0)
    {c : FiniteChartCode} (hR : ∀ᶠ j in atTop, c.Realized (p.finite j ω) (p.scale j) m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, P560.LongParts c (finiteChartCut c (p.finite j ω) (p.scale j) m) δ := by
  have hl : P1311.Legal p ω m c.key.requests := hR.mono fun j hj => hj.1.2.1
  have hS := hR.mono fun j hj => hj.1.2.2.1
  -- sweeps
  obtain ⟨δ₁, h1, h1'⟩ := uniform (Finset.range c.key.schema.sweeps)
    (fun i δ j => δ ≤ (finiteChartCut c (p.finite j ω) (p.scale j) m).1.2.1 i) (fun i δ δ' j h h' => h.trans h') fun i hi => by
    have hi' := Finset.mem_range.1 hi
    rcases P1311.ranked c.key.requests MosaicRequest.isSweep i with h | ⟨n, r, h2, h3, h4⟩
    · exfalso
      have h5 := h (p.finite 0 ω) (p.scale 0) m
      have h6 := congrArg (fun l => (l.filter MosaicRequest.isSweep).length) (P562.finiteMosaicPieces_requests (p.finite 0 ω) (p.scale 0) c.key.requests m)
      simp only [List.filter_map, List.length_map] at h6
      have h7 := List.getElem?_eq_none_iff.1 h5
      change i < ((mosaicRequests c.key.requests).filter MosaicRequest.isSweep).length at hi'
      rw [← h6] at hi'
      exact absurd hi' (not_lt.2 h7)
    · cases r with
      | sweep a t u =>
        obtain ⟨δ, h5, h6⟩ := sweep_long g hG hm hl hS h2
        refine ⟨δ, h5, h6.mono fun j hj => hj.trans_eq ?_⟩
        have h7 : pieceWithSweep (finiteMosaicPieces (p.finite j ω) (p.scale j) c.key.requests m) i = _ := h4 (p.finite j ω) (p.scale j) m
        change _ = (finiteScales c (p.finite j ω) (p.scale j) m).2.1 i
        simp only [finiteScales, dite_eq_left hi', chartCoordinates, mosaicCoordinates, h7, Option.map_some, Option.getD_some]
        rfl
      | _ => cases h3
  -- terminals
  obtain ⟨δ₂, h2, h2'⟩ := uniform (Finset.range (mosaicRequests c.key.requests).length)
    (fun r δ j => ∀ n t, (mosaicRequests c.key.requests)[r]? = some (.terminal n t) →
      δ ≤ (((mosaicTrace (p.finite j ω) n).length - requestStep (p.finite j ω) (p.scale j) (mosaicRequests c.key.requests) m n t : ℕ) : ℝ) / T p j)
    (fun r δ δ' j h h' n t hr => h.trans (h' n t hr)) fun r _ => by
    by_cases h : ∃ n t, (mosaicRequests c.key.requests)[r]? = some (.terminal n t)
    · obtain ⟨n, t, hr⟩ := h
      obtain ⟨δ, h3, h4⟩ := terminal_long g hG hm hl hr
      refine ⟨δ, h3, h4.mono fun j hj n' t' hr' => ?_⟩
      cases hr.symm.trans hr'
      exact hj
    · exact ⟨1, one_pos, .of_forall fun j n t hr => absurd ⟨n, t, hr⟩ h⟩
  refine ⟨min δ₁ δ₂, lt_min h1 h2, ?_⟩
  filter_upwards [h1', h2', hR, g.scale.eventually_gt_atTop 1] with j k1 k2 k3 k4
  refine ⟨fun i hi => (min_le_left _ _).trans (k1 i (Finset.mem_range.2 hi)), fun b i hb => ?_⟩
  obtain ⟨r, n, t, hr, he⟩ := terminal_entry k3 hb
  have hv := k3.1.2.1 _ (List.mem_of_getElem? (P1159.piece_at hr))
  obtain ⟨d, hd⟩ := P1311.state_caller hv.2.1
  obtain ⟨d', z, h3, -, -, -, -, -, -, -, h4, -⟩ := hC c _ _ m k4 (hw j) k3 _ (List.mem_of_getElem? (P1159.piece_at hr)) n t
    (P562.readMosaicPiece_request ..) d hd
  have h5 : rootDuration ((finiteChartCut c (p.finite j ω) (p.scale j) m).2.2 b i) =
      ENNReal.ofReal ((callerTrace (p.finite j ω).2.1 d').length / F05.peelingTime (p.scale j)) := by
    simp only [finiteChartCut, he, h3, Option.map_some, Option.getD_some]
    rfl
  rw [h5, h4]
  refine ENNReal.ofReal_le_ofReal ((min_le_right _ _).trans ?_)
  have h6 := k2 r (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) n t hr
  have h7 : mosaicTrace (p.finite j ω) n = callerTrace (p.finite j ω).2.1 d := by
    change mosaicCaller (p.finite j ω) n = some d at hd
    simp [mosaicTrace, hd]
  rw [h7] at h6
  exact h6

/-- **`P560.Gap3`.** -/
theorem Gap3_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P560.Gap3 := by
  rintro ⟨-, hC⟩ Ω _ p hp
  refine ⟨fun a ε hε => seeds_ok hp a hε, fun c _ => ?_⟩
  obtain ⟨pp, mt, -, mf, -, -, hwt⟩ := hp.basic
  have hb := base_ae hp h1 h3
  have hq := quiet_ae mt (hb.mono fun ω h => h.2)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hs : ∀ᵐ z ∂limitChartMeasure p c bound, z ∈ stableChartEvent p c bound := by
    refine ae_restrict_mem ?_
    have : stableChartEvent p c bound = ⋃ N, ⋂ j ≥ N, finiteChartEvent p c bound j := by
      ext z; simp [stableChartEvent, eventually_atTop]
    rw [this]
    exact .iUnion fun N => .iInter fun j => .iInter fun _ => P1115.event_measurable p c bound j (mf j)
  filter_upwards [hs, ae_restrict_of_ae hq, ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hb),
    ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae hwt)] with z z1 z2 z3 z4
  have z1' : ∀ᶠ j in atTop, z ∈ finiteChartEvent p c bound j := z1
  exact long_parts hC z3.1 z3.2 z2 z4 (z1'.mono fun j hj => hj.2)

end CriticalFK.P1692
#print axioms CriticalFK.P1692.Gap3_of
