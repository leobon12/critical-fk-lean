import CriticalFK.P1587Entry
import CriticalFK.P1587Data
import CriticalFK.P599Plan
import CriticalFK.P591Cut

/-! P1587: the entry data of the disk in the limit. The finite cuts converge at almost every stable sample
(`P599.Gap1`, `P599.Gap2`), so the limit cut is computed at one sample: whole nodes converge (`PrimaryLabels`), and
outer and inner length of the ring around the disk agree in the unit of perimeter (`RingBalance`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1587
open I01 P865 P872 P873

variable {Ω : Type} [MeasurableSpace Ω]

theorem ae_fst {p : PrimaryData Ω} {c : FiniteChartCode} {q : Ω → Prop} (h : ∀ᵐ ω ∂p.law, q ω) :
    ∀ᵐ z ∂allChartMeasure p c, q z.1 :=
  ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae h)

theorem ae_marks {p : PrimaryData Ω} {q : MosaicMarks → Prop} (h : ∀ m, q m) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, q z.2 := .of_forall fun z => h z.2

/-- The limit cut is the limit of the finite cuts, sample by sample. -/
theorem cut_limit (g1 : P599.Gap1) (g2 : P599.Gap2) (hC : I01.ChartCutBorel) (hB : I01.BlockReadoutBorel)
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hb : IsSurfaceBlocks .free x T F L) {c : FiniteChartCode} (hc : c.Separable) :
    ∀ᵐ z ∂allChartMeasure x.primary c, Tendsto
      (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop (𝓝 (L.cut c z)) := by
  obtain ⟨A,hA,h1⟩ := g1 .free c hc
  obtain ⟨B,hB',h2⟩ := g2 .free c hc
  have hm := P599.marked_of_surface .free x hb.1
  let C : SurfaceInput × MosaicMarks → ChartCut c := fun v => (A (P599.treeMarks v),B (P599.treeMarks v))
  have hCm : Measurable C := (hA.comp P599.treeMarks_measurable).prodMk (hB'.comp P599.treeMarks_measurable)
  have hlim : ∀ᵐ z ∂allChartMeasure x.primary c, Tendsto
      (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop
        (𝓝 (C (markedInput x z))) := by
    filter_upwards [h1 Ω x.primary hm, h2 Ω x.primary hm] with z h1 h2
    exact h1.prodMk_nhds h2
  have h3 := P591.cut_eq (G := finiteChartCut) (κ := .free) hC hB hb c C hCm hlim
  filter_upwards [hlim, h3] with z h1 h2
  rw [h2]; exact h1

section Sample
variable {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- Signs of the finite callers. -/
theorem signs_ev (hv : (p.limit ω).tree a = .inr v)
    (h : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)
      atTop (𝓝 ((p.limit ω).tree a))) :
    ∀ᶠ j in atTop, ∀ d, finiteCaller (p.finite j ω) a = some d →
      d.positive = v.2.1 ∧ callerDirection (p.finite j ω).2.1 d = v.2.2.1 := by
  obtain ⟨h1,-⟩ := P874.node_limit hv h
  have hc : Continuous (fun v : S12.PrimaryNode => (v.2.1,v.2.2.1)) := by fun_prop
  have h2 := ((hc.tendsto _).comp h1).eventually
    ((isOpen_discrete ({(v.2.1,v.2.2.1)} : Set (Bool × Bool))).mem_nhds rfl)
  filter_upwards [h2] with j h3 d hd
  simp only [Function.comp_apply, finitePrimary, hd] at h3
  exact Prod.mk.inj h3

theorem rekey_continuous (k : ℕ) : Continuous (P560.rekey k) :=
  continuous_id.sumMap (continuous_const.prodMk continuous_snd)

theorem below_eq (a b : S12.Address) : P560.below a b = P598.below' a b := by
  unfold P560.below P598.below'
  split_ifs <;> cases b <;> rfl

theorem tree_below (a : S12.Address) (T : S12.PrimaryInput) : P560.subtree a T = P598.treeBelow a T := by
  funext b
  unfold P560.subtree P598.treeBelow
  rw [below_eq]; rfl

end Sample

/-- The two numbers of the block from the scales. -/
theorem scale_values {c : FiniteChartCode} {i : ℕ} (hr : c.rows = [[.terminal i]]) (hc : c.Compilable)
    {u : Fin c.key.schema.first.length} {w : Fin c.key.schema.chunks}
    (h : RowCompiles c (.terminal i) (.add (.discrepancy w) (.first u))) (b : Fin c.blocks) (s : ChartScales) :
    scaleParameter c b s = ((fun k => if k = 0 then s.1 u else 0),fun _ => stepWordPath 0 []) := by
  have h1 := compiledRow_unique c hc _ _ h
  have h2 : (compiledRow c (.terminal i)).compile.macroscopic (fun i => s.1 i) = s.1 u := by
    rw [h1]
    simp [S12.IntegerRow.macroscopic, S12.SlotExpression.compile, Pi.single_apply]
  have hs := sweeps_nil (row_eq hr b)
  have hk := chunks_nil (row_eq hr b)
  have hd := dim_one (row_eq hr b)
  unfold scaleParameter
  simp only [hs, hk, List.map_nil, List.append_nil, List.getElem?_nil]
  refine Prod.ext (funext fun k => ?_) rfl
  change ((List.ofFn _ ++ [])[k]?).getD 0 = _
  rw [List.append_nil, List.getElem?_ofFn]
  cases k with
  | zero =>
    rw [dite_eq_left (by omega), Option.getD_some, query_eq hr, h2]; rfl
  | succ k => rw [dite_eq_right (by omega)]; rfl

/-- **The entry data of the disk.** -/
theorem entries_eq (g1 : P599.Gap1) (g2 : P599.Gap2) (hC : I01.ChartCutBorel) (hB : I01.BlockReadoutBorel)
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hb : IsSurfaceBlocks .free x T F L) {c : FiniteChartCode} {i : ℕ} {n n' : S12.Address} {i₀ : ℕ}
    (hS : Sched (P865.reqs c) i n n' i₀) (hr : c.rows = [[.terminal i]]) (hg : c.groups = [[i]]) (hI : c.Independent) (b : Fin c.blocks) :
    ∀ᵐ z ∂allChartMeasure x.primary c, ∀ a v, Follow x.primary z.1 n a → Follow x.primary z.1 n' a.dropLast →
      (x.primary.limit z.1).tree a = .inr v → v.2.1 = true → P598.sourceOf v ≠ 0 →
        entryData c b (L.cut c z) = diskEntry (surfaceInput x z.1) a := by
  have hp : IsMarkedPrimaryExtraction x.primary := P599.marked_of_surface .free x hb.1
  obtain ⟨⟨hscale,-,-,-,-,-,-,hlab,hmesh,-,-,-⟩,-⟩ := hp
  obtain ⟨u,w,hrow,hY⟩ := row_compiles hS
  have hstable : ∀ᵐ z ∂allChartMeasure x.primary c, z ∈ ⋃ bound, stableChartEvent x.primary c bound := by
    refine ae_restrict_mem₀ (NullMeasurableSet.iUnion fun bound => ?_)
    exact (hb.2.2.2.2.2.1.2.2 c bound).1
  filter_upwards [cut_limit g1 g2 hC hB hb (separable hS hr hg hI), ae_fst hlab, ae_fst hmesh, hstable]
    with z hcut hlab hmesh hst a v hN hM hv hpos hsrc
  obtain ⟨bound,hst⟩ := mem_iUnion.1 hst
  have hreal : ∀ᶠ j in atTop, c.Realized (x.primary.finite j z.1) (x.primary.scale j) z.2 :=
    Eventually.mono hst fun j hj => hj.2
  have hsign := signs_ev hv (hlab a).2.2.2
  have hnode : P598.nodeAt (surfaceInput x z.1) a = some v := by
    unfold P598.nodeAt
    rw [show (surfaceInput x z.1).1 a = .inr v from hv]
  -- modes
  have e1 : ∀ k, (L.cut c z).2.1 (some b) k = if k = 0 then modeAt (surfaceInput x z.1) a else freshMode := by
    intro k
    have h1 : Tendsto (fun j => (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.1 (some b) k)
        atTop (𝓝 ((L.cut c z).2.1 (some b) k)) := by
      have hc : Continuous fun s : ChartCut c => s.2.1 (some b) k :=
        (continuous_apply k).comp ((continuous_apply (some b)).comp (continuous_fst.comp continuous_snd))
      exact (hc.tendsto _).comp hcut
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [hsign, hN] with j h2 ⟨d,h3,h4⟩
    obtain ⟨h5,h6⟩ := h2 d h3
    rw [cut_modes hr hS.terminal h4 (h5.trans hpos), h5, h6]
    simp only [modeAt, hnode, Option.map_some, Option.getD_some, fresh_mode hsrc, P598.signOf]
  -- trees
  have e2 : ∀ k, (L.cut c z).2.2 (some b) k =
      if k = 0 then P598.treeBelow a (surfaceInput x z.1).1 else S12.emptyPrimary := by
    intro k
    have h1 : Tendsto (fun j => (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).2.2 (some b) k)
        atTop (𝓝 ((L.cut c z).2.2 (some b) k)) := by
      have hc : Continuous fun s : ChartCut c => s.2.2 (some b) k :=
        (continuous_apply k).comp ((continuous_apply (some b)).comp (continuous_snd.comp continuous_snd))
      exact (hc.tendsto _).comp hcut
    have h2 : Tendsto (fun j => if k = 0 then P560.subtree a (finitePrimary (x.primary.finite j z.1)
        (x.primary.scale j) (pairAreaUnit (x.primary.scale j))) else S12.emptyPrimary) atTop
        (𝓝 (if k = 0 then P598.treeBelow a (surfaceInput x z.1).1 else S12.emptyPrimary)) := by
      by_cases hk : k = 0
      · simp only [hk, ite_true]
        rw [← tree_below]
        exact tendsto_pi_nhds.2 fun e => ((rekey_continuous _).tendsto _).comp (hlab (P560.below a e)).2.2.2
      · simp only [hk, ite_false]; exact tendsto_const_nhds
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [hsign, hN] with j h3 ⟨d,h4,h5⟩
    rw [cut_trees hr hS.terminal h5 ((h3 d h4).1.trans hpos), P560.subtree_finitePrimary _ _ _ h4]
  -- the size
  have e3 : (L.cut c z).1.1 u = perimAt (surfaceInput x z.1) a := by
    have h1 : Tendsto (fun j => (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).1.1 u)
        atTop (𝓝 ((L.cut c z).1.1 u)) := by
      have hc : Continuous fun s : ChartCut c => s.1.1 u :=
        (continuous_apply u.val).comp (continuous_fst.comp continuous_fst)
      exact (hc.tendsto _).comp hcut
    have h2 : perimAt (surfaceInput x z.1) a = (x.primary.limit z.1).perimeter a := by
      simp only [perimAt, hnode, Option.map_some, Option.getD_some, P598.perimOf, P598.sideOf]
      simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv]
    rw [h2]
    have h3 := P874.length_limit (F := fun j => ((finiteCaller (x.primary.finite j z.1) a).elim 0
      fun d => (d.disk.filling.1 : ℝ)) / x.primary.scale j) hscale hv (hlab a).2.2.2
      (.of_forall fun j d hd => by simp only [hd]; rfl)
    refine tendsto_nhds_unique h1 (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [(Metric.tendsto_nhds.1 h3) (ε/2) (half_pos hε), hmesh.2.2.2.1 a.dropLast (ε/2) (half_pos hε),
      hN, hM, hreal, hscale.eventually_gt_atTop 0] with j h4 h5 ⟨d,h6,h7⟩ ⟨d',h8,h9⟩ h10 h11
    obtain ⟨r,s,i₁,ε',hn,k0,k1,k2⟩ := hS.mother
    obtain ⟨D,d₁,e,side,runs,-,-,q1,q2,q3,q4,-,q5⟩ := ring_data hS h10.1 hn k0 k1 k2
    obtain rfl := Option.some.inj (h7.symm.trans q1)
    have h12 : e ∈ requestTrace (x.primary.finite j z.1) a.dropLast := by
      have e1 : requestTrace (x.primary.finite j z.1) a.dropLast = mosaicTrace (x.primary.finite j z.1) n' := by
        simp [requestTrace, mosaicTrace, h8, h9]
      rw [e1]; exact q2
    have h13 := h5 e h12 side runs q3
    simp only [h6, Option.elim_some] at h4
    have h14 : (finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2).1.1 u =
        (runs.length : ℝ) / x.primary.scale j := by
      change (if h : u.val < c.key.schema.first.length then
        ((chartCoordinates c.key (x.primary.finite j z.1) (x.primary.scale j) z.2).Y ⟨u.val,h⟩ : ℝ) /
          x.primary.scale j else 0) = _
      rw [dite_eq_left u.2, show (⟨u.val,u.2⟩ : Fin _) = u from rfl, hY, q5]
      norm_num
    rw [h14]
    rw [Real.dist_eq] at h4 ⊢
    rw [q4] at h13
    have h15 : |(runs.length : ℝ) / x.primary.scale j - d.disk.filling.1 / x.primary.scale j| < ε/2 := by
      rw [← sub_div, abs_div, abs_of_pos h11, div_lt_iff₀ h11]
      exact h13
    calc _ ≤ _ := abs_sub_le _ ((d.disk.filling.1 : ℝ) / x.primary.scale j) _
      _ < ε := by linarith
  -- together
  have hmode : ∀ k, normalMode ((L.cut c z).2.1 (some b) k) = (L.cut c z).2.1 (some b) k := by
    intro k
    refine normalMode_fresh _ ?_
    rw [e1]
    split_ifs
    · simp only [modeAt, hnode, Option.map_some, Option.getD_some, fresh_mode hsrc]
    · rfl
  unfold entryData diskEntry
  refine Prod.ext ?_ (Prod.ext (funext fun k => ?_) (funext fun k => ?_))
  · change scaleParameter c b (L.cut c z).1 = _
    rw [scale_values hr (compilable hS hr hI) hrow, e3]
  · change normalMode _ = _
    rw [hmode, e1]
  · change normalTree _ _ = _
    rw [normalTree_fresh, e2]
    rw [e1]
    split_ifs
    · simp only [modeAt, hnode, Option.map_some, Option.getD_some, fresh_mode hsrc]
    · rfl

end CriticalFK.P1587
#print axioms CriticalFK.P1587.entries_eq
