import CriticalFK.P2119Fixed

/-! P2119: `P1191.Gap2` from the three statements on single maps: marks averaged, codes which are not `Shut` vanish in the limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P2119
open I01 P564
open P1191 (fillingLaw fillingsLaw fillingLaw_probability fillingsLaw_probability)
-- `P1191` and `P564` use the other (equal) instance on `Option ℕ`.
attribute [-instance] P165.instMeasurableSpaceOptionNat_criticalFK

theorem header_measurable (hcb : ChartCutBorel) (c : FiniteChartCode) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => header c P z.2 z.1 := by
  have hr : Measurable fun z : PalmSample × MosaicMarks => (outsideOf c (finiteChartCut c z.1 P z.2)).2 :=
    comp_at (measurable_snd.comp (measurable_outsideOf c)) (fun z : PalmSample × MosaicMarks => finiteChartCut c z.1 P z.2) (hcb c P)
  refine ((measurable_fst.comp hr).prodMk (measurable_fst.comp (measurable_snd.comp hr))).prodMk (measurable_pi_iff.2 fun i => ?_)
  have h1 := (measurable_of_countable fun d : DiskCode => d.2.2.map (·.filling.1)).comp (nuisanceCode_measurable c P i)
  convert h1 using 1
  funext z
  simp only [Function.comp_apply, codeOf, Option.map_map]
  rfl

theorem fill_measurable (c : FiniteChartCode) (P : ℝ) : Measurable fun z : PalmSample × MosaicMarks => fill c P z.2 z.1 := by
  refine measurable_pi_iff.2 fun i => ?_
  have h1 := (measurable_of_countable codeFilling).comp (nuisanceCode_measurable c P i)
  convert h1 using 1
  funext z
  simp only [Function.comp_apply, codeOf, codeFilling, fill, Option.map_map]
  rfl

theorem not_shut_not_balanced {c : FiniteChartCode} (hc : ¬ Shut c) (P : ℝ) (x : PalmSample) (m : MosaicMarks) : ¬ H22.Balanced c P x m := by
  rintro ⟨⟨_, h1, _, h2, _, h3⟩, _⟩
  exact hc ⟨h1, h2.1, h3⟩

theorem markLaw_sfinite : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := P1302.seedLaw_prob
  have : IsProbabilityMeasure seedsLaw := P1302.seedsLaw_prob
  unfold mosaicMarkLaw; infer_instance

/-- Realized charts with the key k and bounded marks. -/
def keyEvent (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : Set (PalmSample × MosaicMarks) :=
  {z | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2 ∧ rawChartKey c z.1 P z.2 = k}

theorem keyEvent_measurable (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (k : RawChartKey c) : MeasurableSet (keyEvent c bound P k) :=
  measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and ((P1115.realized_measurable c P).and
    (measurableSet_setOfPred.1 (rawChartKey_measurable c P (measurableSet_singleton k)))))

/-- Averaging over the marks. -/
theorem averaged (h1 : CellLaw) (h2 : ReadSame) (h3 : Surgery) (hcb : ChartCutBorel) {c : FiniteChartCode} (hc : c.Separable) (hs : Shut c)
    {P : ℝ} (hP : 1 < P) (bound : ℕ) (k : RawChartKey c) (I : Finset ℕ) {Ψ : Header × (I → S08.Filling) → ℝ} (hΨ : Measurable Ψ) {b : ℝ}
    (hb : ∀ e, |Ψ e| ≤ b) :
    ∫ z in keyEvent c bound P k, Ψ (header c P z.2 z.1, fun i : I => fill c P z.2 z.1 i) ∂(pairLaw P).prod mosaicMarkLaw =
      ∫ z in keyEvent c bound P k, ∫ d, Ψ (header c P z.2 z.1, d) ∂fillingsLaw I (header c P z.2 z.1).2 ∂(pairLaw P).prod mosaicMarkLaw := by
  have hprob : IsProbabilityMeasure (pairLaw P) := P659.pairLaw_probability P505.ring_law (by linarith)
  have := markLaw_sfinite
  have hE := keyEvent_measurable c bound P k
  have hH := header_measurable hcb c P
  have hF : Measurable fun z : PalmSample × MosaicMarks => fun i : I => fill c P z.2 z.1 i :=
    measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℕ)).comp (fill_measurable c P)
  have hfin : (pairLaw P).prod mosaicMarkLaw (keyEvent c bound P k) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (t := univ ×ˢ {m | boundedChartMarks c bound m}) fun z hz => ⟨mem_univ _, hz.1⟩)
    rw [Measure.prod_prod, measure_univ, one_mul]
    exact (P1302.boundedMarks_finite c bound).ne
  have m2 : Measurable fun h : Header => ∫ d, Ψ (h, d) ∂fillingsLaw I h.2 :=
    (hΨ.stronglyMeasurable.integral_kernel_prod_right' (κ := fillKernel I)).measurable
  have b2 : ∀ h : Header, |∫ d, Ψ (h, d) ∂fillingsLaw I h.2| ≤ b := fun h => by
    have := fillingsLaw_probability I h.2
    simpa using norm_integral_le_of_norm_le_const (μ := fillingsLaw I h.2) (f := fun d => Ψ (h, d)) (C := b) (.of_forall fun d => hb (h, d))
  have hr : IsFiniteMeasure (((pairLaw P).prod mosaicMarkLaw).restrict (keyEvent c bound P k)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have go : ∀ f : PalmSample × MosaicMarks → ℝ, Measurable f → (∀ z, |f z| ≤ b) →
      ∫ z in keyEvent c bound P k, f z ∂(pairLaw P).prod mosaicMarkLaw =
        ∫ m, ∫ x, (keyEvent c bound P k).indicator f (x, m) ∂pairLaw P ∂mosaicMarkLaw := by
    intro f hf hfb
    rw [← integral_indicator hE, integral_prod_symm]
    exact (integrable_indicator_iff hE).2 (Integrable.of_bound hf.aestronglyMeasurable b (.of_forall hfb))
  rw [go (fun z => Ψ (header c P z.2 z.1, fun i : I => fill c P z.2 z.1 i)) (hΨ.comp (hH.prodMk hF)) (fun z => hb _),
    go (fun z => ∫ d, Ψ (header c P z.2 z.1, d) ∂fillingsLaw I (header c P z.2 z.1).2) (m2.comp hH) (fun z => b2 _)]
  refine integral_congr_ae (.of_forall fun m => ?_)
  dsimp only
  by_cases hm : boundedChartMarks c bound m
  · have hm1 : Measurable fun x : PalmSample => (x, m) := measurable_id.prodMk measurable_const
    have hE1 : MeasurableSet {x | c.Realized x P m ∧ rawChartKey c x P m = k} := by
      have : {x | c.Realized x P m ∧ rawChartKey c x P m = k} = (fun x => (x, m)) ⁻¹' keyEvent c bound P k := by
        ext x; simp [keyEvent, hm]
      rw [this]; exact hm1 hE
    have e : ∀ f : PalmSample × MosaicMarks → ℝ, ∫ x, (keyEvent c bound P k).indicator f (x, m) ∂pairLaw P =
        ∫ x in {x | c.Realized x P m ∧ rawChartKey c x P m = k}, f (x, m) ∂pairLaw P := by
      intro f
      rw [← integral_indicator hE1]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [indicator, keyEvent, hm]
    rw [e, e]
    have hH1 : Measurable (header c P m) := comp_at hH (fun x : PalmSample => (x, m)) hm1
    have hF1 : Measurable (fill c P m) := comp_at (fill_measurable c P) (fun x : PalmSample => (x, m)) hm1
    exact fixed_law h1 h2 h3 hc hs hP m k hE1 hH1 hF1 I hΨ hb
  · have e : ∀ (f : PalmSample × MosaicMarks → ℝ) x, (keyEvent c bound P k).indicator f (x, m) = 0 := fun f x =>
      indicator_of_notMem (fun h => hm h.1) _
    simp only [e]

theorem law_probability {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : IsPrimaryExtraction p) : IsProbabilityMeasure p.law := ⟨by
  have hprob : IsProbabilityMeasure (pairLaw (p.scale 0)) := P659.pairLaw_probability P505.ring_law (h.2.1 0).1
  have e := measure_univ (μ := pairLaw (p.scale 0))
  rwa [← (h.2.1 0).2.2, Measure.map_apply (h.2.1 0).2.1 .univ, preimage_univ] at e⟩

theorem samples_law {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} (h : IsPrimaryExtraction p) (j : ℕ) :
    Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) ∧
      (pairLaw (p.scale j)).prod mosaicMarkLaw = (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) := by
  have := markLaw_sfinite
  have := law_probability h
  have hpm := (h.2.1 j).2.1
  refine ⟨hpm.prodMap measurable_id, ?_⟩
  rw [← (h.2.1 j).2.2]
  conv_lhs => rw [← Measure.map_id (μ := mosaicMarkLaw)]
  exact Measure.map_prod_map _ _ hpm measurable_id

/-- Codes which are not `Shut` carry no limit charts. -/
theorem shut_limit (h1 : S48.TreeExists) (h3 : S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}
    {L : BlockLimits Ω} (h : IsBlockExtraction p F L) {c : FiniteChartCode} (hc : c.Separable) (hn : ¬ Shut c) (bound : ℕ) :
    limitChartMeasure p c bound = 0 := by
  have hx := h.1.1
  have := markLaw_sfinite
  have := law_probability hx
  let P : ℕ → ℝ := fun j => if 1 < p.scale j then p.scale j else 2
  have hP1 : ∀ j, 1 < P j := fun j => by dsimp only [P]; split_ifs with q <;> [exact q; norm_num]
  have hev : ∀ᶠ j in atTop, P j = p.scale j := (hx.1.eventually_gt_atTop 1).mono fun j hj => ite_eq_left hj
  have hPl : Tendsto P atTop atTop := hx.1.congr' (hev.mono fun j hj => hj.symm)
  have hm := P1926.mostly h1 h3 c hc bound P hP1 hPl
  have hz : Tendsto (fun j => finiteChartMeasure p c bound j univ) atTop (𝓝 0) := by
    refine hm.congr' (hev.mono fun j hj => ?_)
    obtain ⟨hφ, e2⟩ := samples_law hx j
    have e3 : {z | z ∈ P1402.chartEvent c bound (P j) ∧ ¬ H22.Balanced c (P j) z.1 z.2} = P1402.chartEvent c bound (P j) := by
      ext z; exact ⟨fun q => q.1, fun q => ⟨q, not_shut_not_balanced hn _ _ _⟩⟩
    have hE : MeasurableSet (P1402.chartEvent c bound (p.scale j)) :=
      measurableSet_setOfPred.2 (((P1115.bounded_measurable c bound).comp measurable_snd).and (P1115.realized_measurable c _))
    rw [e3, hj, e2, Measure.map_apply hφ hE]
    exact (Measure.restrict_apply_univ _).symm
  refine Measure.measure_univ_eq_zero.1 ?_
  rw [limitChartMeasure, Measure.restrict_apply_univ]
  have hsub : stableChartEvent p c bound ⊆ ⋃ n, ⋂ j ≥ n, finiteChartEvent p c bound j := fun z hz => by
    obtain ⟨n, hn⟩ := eventually_atTop.1 hz
    exact mem_iUnion.2 ⟨n, mem_iInter₂.2 hn⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n => ?_)
  refine le_antisymm (ge_of_tendsto hz ((eventually_ge_atTop n).mono fun j hj => ?_)) bot_le
  rw [finiteChartMeasure, Measure.restrict_apply_univ]
  exact measure_mono (biInter_subset_of_mem hj)

/-- **The assembly.** -/
theorem Gap2_from (h1 : CellLaw) (h2 : ReadSame) (h3 : Surgery) (hcb : ChartCutBorel) (ht : S48.TreeExists) (hf : S48.FanTheorem) :
    CriticalFK.P1191.Gap2 := by
  unfold P1191.Gap2
  rw [P1191.rules_same]
  intro Ω _ p F L h c hc bound
  change c.Separable at hc
  by_cases hs : Shut c
  swap
  · refine ⟨∅, ?_, fun s hs => hs.elim⟩
    change ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), s ∈ (∅ : Set ChartScales)
    rw [shut_limit ht hf h hc hs bound, Measure.map_zero]
    exact ae_zero ▸ trivial
  refine ⟨univ, .of_forall fun _ => mem_univ _, fun s _ a _ I Ψ B hΨ hB => ?_⟩
  have hx := h.1.1
  refine tendsto_const_nhds.congr' ((hx.1.eventually_gt_atTop 1).mono fun j hj => ?_)
  symm
  rw [sub_eq_zero]
  obtain ⟨hφ, e2⟩ := samples_law hx j
  have hE := keyEvent_measurable c bound (p.scale j) (a j)
  have hH := header_measurable hcb c (p.scale j)
  have hF : Measurable fun z : PalmSample × MosaicMarks => fun i : I => fill c (p.scale j) z.2 z.1 i :=
    measurable_pi_iff.2 fun i : I => (measurable_pi_apply (i : ℕ)).comp (fill_measurable c (p.scale j))
  have m2 : Measurable fun h : Header => ∫ d, Ψ j (h, d) ∂fillingsLaw I h.2 :=
    ((hΨ j).stronglyMeasurable.integral_kernel_prod_right' (κ := fillKernel I)).measurable
  have key := averaged h1 h2 h3 hcb hc hs hj bound (a j) I (hΨ j) (hB j)
  have hm : Measurable fun z => finiteKey p c j z := finiteKey_measurable (hx.2.1 j).2.1
  have e0 : P1191.conditional P1191.currentRules p c bound j (a j) =
      (finiteChartMeasure p c bound j {z | finiteKey p c j z = a j})⁻¹ •
        (p.law.prod mosaicMarkLaw).restrict (Prod.map (p.finite j) id ⁻¹' keyEvent c bound (p.scale j) (a j)) := by
    change _ • (Measure.restrict (Measure.restrict _ _) _) = _
    have hk : MeasurableSet {z | P1300.At.finiteKey P1191.currentRules p c j z = a j} := hm (measurableSet_singleton (a j))
    rw [Measure.restrict_restrict hk]
    congr 2
    ext z
    exact ⟨fun q => ⟨q.2.1, q.2.2, q.1⟩, fun q => ⟨q.2.2, q.1, q.2.1⟩⟩
  have e1 : ∀ f : PalmSample × MosaicMarks → ℝ, Measurable f →
      ∫ z, f (p.finite j z.1, z.2) ∂P1191.conditional P1191.currentRules p c bound j (a j) =
        ((finiteChartMeasure p c bound j {z | finiteKey p c j z = a j})⁻¹).toReal •
          ∫ z in keyEvent c bound (p.scale j) (a j), f z ∂(pairLaw (p.scale j)).prod mosaicMarkLaw := by
    intro f hf
    rw [e0, integral_smul_measure, e2, Measure.restrict_map hφ hE, integral_map hφ.aemeasurable hf.aestronglyMeasurable]
    rfl
  have e3 := e1 (fun z => Ψ j (header c (p.scale j) z.2 z.1, fun i : I => fill c (p.scale j) z.2 z.1 i)) ((hΨ j).comp (hH.prodMk hF))
  have e4 := e1 (fun z => ∫ d, Ψ j (header c (p.scale j) z.2 z.1, d) ∂fillingsLaw I (header c (p.scale j) z.2 z.1).2) (m2.comp hH)
  rw [key, ← e4] at e3
  have e5 : ∀ z i, (tapeOfEntry p c j z i).1 = fill c (p.scale j) z.2 (p.finite j z.1) i := by
    intro z i
    unfold tapeOfEntry fill entryAt
    cases nuisanceEntry c (p.finite j z.1) (p.scale j) z.2 i <;> rfl
  simp only [e5]
  exact e3

end CriticalFK.P2119
#print axioms CriticalFK.P2119.Gap2_from
