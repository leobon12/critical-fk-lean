import CriticalFK.P1302Main
import CriticalFK.P551Marks

/-! P1302: exhaustion by tubes follows from two facts: at almost every sample the SIZES of the
charts stay in one tube along the sequence, and the DISCREPANCIES are tight in law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01

/-- All clauses of `InBounds` except the one for the discrepancies. -/
def SizesOk (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  (∀ n ∈ (finiteMosaicPieces x P c.key.requests m).flatMap pieceSizes ++ rimSizes c x ++
    [palmBlue x, palmRed x], P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P) ∧
  (∀ i, |((chartCoordinates c.key x P m).Y i : ℝ)| ≤ K * P) ∧
  (∀ i, F05.peelingTime P / K ≤ (chartCoordinates c.key x P m).elapsed i ∧
    ((chartCoordinates c.key x P m).elapsed i : ℝ) ≤ K * F05.peelingTime P) ∧
  ∀ j, P / K ≤ (mosaicOuter x P c.key.requests m j : ℝ)

/-- Discrepancies of order √P, and a bounded first run of the central ring; no sweep
along a bare tree. -/
def DiscOk (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks) : Prop :=
  (∀ j, |((chartCoordinates c.key x P m).e j : ℝ)| ≤ K * Real.sqrt P) ∧ 
    (centralHead x : ℝ) ≤ K ∧ LiveSweeps (finiteMosaicPieces x P c.key.requests m)

theorem inBounds_iff (c : FiniteChartCode) (K P : ℝ) (x : PalmSample) (m : MosaicMarks) :
    InBounds c K P x m ↔ SizesOk c K P x m ∧ DiscOk c K P x m := by
  unfold InBounds SizesOk DiscOk; tauto

theorem SizesOk.mono {c : FiniteChartCode} {K K' P : ℝ} {x : PalmSample} {m : MosaicMarks}
    (hP : 1 < P) (hK : 1 ≤ K) (h : K ≤ K') (hs : SizesOk c K P x m) : SizesOk c K' P x m := by
  have hP0 : 0 < P := by linarith
  have hT := peelingTime_pos hP
  have h1 : P / K' ≤ P / K := div_le_div_of_nonneg_left hP0.le (by linarith) h
  have h2 : K * P ≤ K' * P := by gcongr
  have h3 : F05.peelingTime P / K' ≤ F05.peelingTime P / K :=
    div_le_div_of_nonneg_left hT.le (by linarith) h
  have h4 : K * F05.peelingTime P ≤ K' * F05.peelingTime P := by gcongr
  exact ⟨fun n hn => ⟨h1.trans (hs.1 n hn).1, (hs.1 n hn).2.trans h2⟩,
    fun i => (hs.2.1 i).trans h2,
    fun i => ⟨h3.trans (hs.2.2.1 i).1, (hs.2.2.1 i).2.trans h4⟩, fun j => h1.trans (hs.2.2.2 j)⟩

theorem DiscOk.mono {c : FiniteChartCode} {K K' P : ℝ} {x : PalmSample} {m : MosaicMarks}
    (h : K ≤ K') (hs : DiscOk c K P x m) : DiscOk c K' P x m :=
  ⟨fun j => (hs.1 j).trans (by gcongr), hs.2.1.trans h, hs.2.2⟩

theorem sizesOk_measurable (c : FiniteChartCode) (K P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => SizesOk c K P z.1 z.2 := by
  have h1 : Measurable fun z : PalmSample × MosaicMarks =>
      (finiteMosaicPieces z.1 P c.key.requests z.2).flatMap pieceSizes ++ rimSizes c z.1 ++
        [palmBlue z.1, palmRed z.1] := by
    have := (measurable_of_countable (fun p : List ℕ × List ℕ => p.1 ++ p.2)).comp
      ((sizes_measurable c P).prodMk ((rims_measurable c).comp measurable_fst))
    simpa only [Function.comp_def, List.append_assoc] using this
  obtain ⟨hY,-⟩ := coordinates_measurable c P
  refine Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_ ?_))
  · exact (measurable_of_countable (fun l : List ℕ => ∀ n ∈ l, P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * P)).comp h1
  · exact Measurable.forall fun i => (measurable_of_countable (fun n : ℤ => |(n : ℝ)| ≤ K * P)).comp (hY i)
  · exact Measurable.forall fun i => (measurable_of_countable (fun n : ℕ =>
      F05.peelingTime P / K ≤ (n : ℝ) ∧ (n : ℝ) ≤ K * F05.peelingTime P)).comp (elapsed_measurable c P i)
  · exact Measurable.forall fun j => (measurable_of_countable (fun n : ℤ => P / K ≤ (n : ℝ))).comp
      (outer_measurable c P j)

/-- Bounded marks have finite mass. -/
theorem boundedMarks_finite (c : FiniteChartCode) (bound : ℕ) :
    mosaicMarkLaw {m | boundedChartMarks c bound m} < ∞ := by
  have hS := P551.rankBox_finite (mosaicRequests c.key.requests).length bound
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  have hsub : {m : MosaicMarks | boundedChartMarks c bound m} ⊆
      univ ×ˢ P551.rankBox (mosaicRequests c.key.requests).length bound :=
    fun m hm => ⟨trivial, hm.1.1, hm.2⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [mosaicMarkLaw, Measure.prod_prod, measure_univ, one_mul, Measure.count_apply_finite _ hS]
  exact ENNReal.natCast_lt_top _

/-- A uniform bound from an almost sure one, on a set of finite mass. -/
theorem uniform_of_ae {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (F : ℕ → ℕ → Set A) (hm : ∀ K j, MeasurableSet (F K j)) (hF : ∀ K j, F (K+1) j ⊆ F K j)
    (h : ∀ᵐ z ∂μ, ∃ K, ∀ᶠ j in atTop, z ∉ F K j) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K, ∀ᶠ j in atTop, μ (F K j) ≤ ε := by
  set G : ℕ → Set A := fun K => ⋂ J, ⋃ j ≥ J, F K j with hG
  have hU : ∀ K J, MeasurableSet (⋃ j ≥ J, F K j) := fun K J =>
    .iUnion fun j => .iUnion fun _ => hm K j
  have hGm : ∀ K, MeasurableSet (G K) := fun K => .iInter fun J => hU K J
  have hanti : Antitone G := antitone_nat_of_succ_le fun K => iInter_mono fun J =>
    iUnion₂_mono fun j _ => hF K j
  have h0 : μ (⋂ K, G K) = 0 := by
    refine measure_mono_null (fun z hz => ?_) h
    simp only [mem_compl_iff, mem_setOf_eq, not_exists]
    intro K hK
    obtain ⟨J, hJ⟩ := eventually_atTop.1 hK
    obtain ⟨j, hj, hz'⟩ := mem_iUnion₂.1 (mem_iInter.1 (mem_iInter.1 hz K) J)
    exact hJ j hj hz'
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (fun K => (hGm K).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at h1
  obtain ⟨K, hK⟩ := (h1.eventually (gt_mem_nhds hε)).exists
  refine ⟨K, ?_⟩
  have h2 := tendsto_measure_iInter_atTop (μ := μ) (s := fun J => ⋃ j ≥ J, F K j)
    (fun J => (hU K J).nullMeasurableSet)
    (fun a b hab => iUnion₂_subset fun j hj => subset_iUnion₂_of_subset j (hab.trans hj) subset_rfl)
    ⟨0, measure_ne_top _ _⟩
  obtain ⟨J, hJ⟩ := (h2.eventually (gt_mem_nhds hK)).exists
  filter_upwards [eventually_ge_atTop J] with j hj
  exact (measure_mono (subset_iUnion₂_of_subset j hj subset_rfl)).trans hJ.le

/-- SIZES: at almost every sample the charts of type c stay in one tube, as long as they exist. -/
def SizesStay : Prop :=
  OnBlockCharts fun p _ _ c => (∀ j, 1 < p.scale j) →
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop,
      c.Realized (p.finite j z.1) (p.scale j) z.2 →
        SizesOk c K (p.scale j) (p.finite j z.1) z.2

/-- DISCREPANCIES: tight in the unit √P, as long as the sizes are in a tube. -/
def DiscTight : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (bound : ℕ) (K : ℝ), 1 ≤ K → ∀ ε : ℝ, 0 < ε →
    ∃ K' P₀ : ℝ, 1 ≤ K' ∧ ∀ P ≥ P₀, ((pairLaw P).prod mosaicMarkLaw)
      {z | boundedChartMarks c bound z.2 ∧ c.Realized z.1 P z.2 ∧ SizesOk c K P z.1 z.2 ∧
        ¬ DiscOk c K' P z.1 z.2} ≤ ENNReal.ofReal ε

/-- The old gap from the two pieces. -/
theorem tubes_of (h₁ : SizesStay) (h₂ : DiscTight) {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) (F : LocalReaders) (L : BlockLimits Ω) (hex : IsBlockExtraction p F L)
    (c : FiniteChartCode) (hc : c.Separable) (hP : ∀ j, 1 < p.scale j) (bound : ℕ) (ε : ℝ)
    (hε : 0 < ε) : ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ j in atTop, finiteChartMeasure p c bound j
      {z | ¬ InBounds c K (p.scale j) (p.finite j z.1) z.2} ≤ ENNReal.ofReal ε := by
  have hfin : ∀ j, Measurable (p.finite j) := fun j => (hex.1.1.2.1 j).2.1
  have hmap : ∀ j, p.law.map (p.finite j) = pairLaw (p.scale j) := fun j => (hex.1.1.2.1 j).2.2
  have : IsProbabilityMeasure p.law := by
    have : IsProbabilityMeasure (pairLaw (p.scale 0)) :=
      P659.pairLaw_probability P505.ring_law (hex.1.1.2.1 0).1
    refine ⟨?_⟩
    rw [← preimage_univ (f := p.finite 0), ← Measure.map_apply (hfin 0) .univ, hmap, measure_univ]
  have hB : MeasurableSet {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} :=
    measurableSet_setOfPred.2 ((P1115.bounded_measurable c bound).comp measurable_snd)
  set μ := (p.law.prod mosaicMarkLaw).restrict {z | boundedChartMarks c bound z.2} with hμ
  have hfinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    rw [hμ, Measure.restrict_apply_univ]
    have : {z : Ω × MosaicMarks | boundedChartMarks c bound z.2} =
        univ ×ˢ {m | boundedChartMarks c bound m} := by ext; simp
    rw [this, Measure.prod_prod, measure_univ, one_mul]
    exact boundedMarks_finite c bound
  have hφ : ∀ j, Measurable (Prod.map (p.finite j) id : Ω × MosaicMarks → PalmSample × MosaicMarks) :=
    fun j => (hfin j).prodMap measurable_id
  set S : ℕ → ℕ → Set (Ω × MosaicMarks) := fun K j =>
    {z | c.Realized (p.finite j z.1) (p.scale j) z.2 ∧
      ¬ SizesOk c (K+1 : ℕ) (p.scale j) (p.finite j z.1) z.2} with hS
  have hSm : ∀ K j, MeasurableSet (S K j) := fun K j => measurableSet_setOfPred.2
    (((P1115.realized_measurable c (p.scale j)).comp (hφ j)).and
      ((sizesOk_measurable c _ _).comp (hφ j)).not)
  obtain ⟨K, hK⟩ := uniform_of_ae μ S hSm
    (fun K j z hz => ⟨hz.1, fun h => hz.2 (h.mono (hP j) (by simp) (by push_cast; linarith))⟩)
    (by
      refine ae_restrict_of_ae ?_
      filter_upwards [h₁ Ω p F L hex c hc hP] with z hz
      obtain ⟨K, hK1, hK⟩ := hz
      obtain ⟨n, hn⟩ := exists_nat_ge K
      refine ⟨n, ?_⟩
      filter_upwards [hK] with j hj hbad
      exact hbad.2 ((hj hbad.1).mono (hP j) hK1 (hn.trans (by push_cast; linarith))))
    (ENNReal.ofReal_pos.2 (half_pos hε))
  obtain ⟨K', P₀, hK', hd⟩ := h₂ c hc bound (K+1 : ℕ) (by simp) (ε/2) (half_pos hε)
  refine ⟨max (K+1 : ℕ) K', le_max_of_le_right hK', ?_⟩
  filter_upwards [hK, hex.1.1.1.eventually_ge_atTop P₀] with j h1 h2
  set D : Set (PalmSample × MosaicMarks) := {z | boundedChartMarks c bound z.2 ∧
    c.Realized z.1 (p.scale j) z.2 ∧ SizesOk c (K+1 : ℕ) (p.scale j) z.1 z.2 ∧
        ¬ DiscOk c K' (p.scale j) z.1 z.2} with hD
  have h3 : (p.law.prod mosaicMarkLaw) ((Prod.map (p.finite j) id) ⁻¹' D) ≤ ENNReal.ofReal (ε/2) := by
    refine le_trans (Measure.le_map_apply (hφ j).aemeasurable _) ?_
    have : (p.law.prod mosaicMarkLaw).map (Prod.map (p.finite j) id) =
        (pairLaw (p.scale j)).prod mosaicMarkLaw := by
      rw [← hmap, ← Measure.map_prod_map _ _ (hfin j) measurable_id, Measure.map_id]
    rw [this]
    exact hd _ h2
  rw [finiteChartMeasure, Measure.restrict_apply' (P1115.event_measurable p c bound j (hfin j))]
  calc _ ≤ (p.law.prod mosaicMarkLaw) ((S K j ∩ {z | boundedChartMarks c bound z.2}) ∪
        (Prod.map (p.finite j) id) ⁻¹' D) := by
        refine measure_mono ?_
        rintro z ⟨hz, hb, hr⟩
        by_cases hs : SizesOk c (K+1 : ℕ) (p.scale j) (p.finite j z.1) z.2
        · refine .inr ⟨hb, hr, hs, fun hd => hz ?_⟩
          exact (inBounds_iff _ _ _ _ _).2
            ⟨hs.mono (hP j) (by simp) (le_max_left _ _), hd.mono (le_max_right _ _)⟩
        · exact .inl ⟨⟨hr, hs⟩, hb⟩
    _ ≤ ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) := by
        refine (measure_union_le _ _).trans (add_le_add ?_ h3)
        rw [← Measure.restrict_apply' hB]; exact h1
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

end CriticalFK.P1302
