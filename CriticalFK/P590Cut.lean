import CriticalFK.P590Base

/-! P590: joint readings are Borel, and the paths of the primary tree and of the cut of a chart are tight, for both
kinds of extractions (proofs of `P551Finite`, `P967Primary`, `P967Cut`, `P1665`, `P1666` with `Hyp`). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P590
open S08 I01 P1153 P1311

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω}

theorem stage_measurable (hp : Hyp p) (j : ℕ) : Measurable (fun z : Ω × MosaicMarks => (p.finite j z.1,z.2)) :=
  ((hp.meas j).comp measurable_fst).prodMk measurable_snd

theorem primary_measurable (hp : Hyp p) (j : ℕ) : Measurable (fun z : Ω × MosaicMarks =>
    finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j))) :=
  (P551.finitePrimary_measurable P505.FiniteFanRealization_of (hp.pos j)).comp ((hp.meas j).comp measurable_fst)

theorem cutAt_measurable (hp : Hyp p) (c : FiniteChartCode) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks => finiteChartCut c (p.finite j z.1) (p.scale j) z.2) := by
  convert (P967.cut_borel c (p.scale j)).comp (stage_measurable hp j) using 1
  funext z
  rfl

theorem pairAt_measurable (hp : Hyp p) {F : LocalReaders} (hF : F.Borel) (c : FiniteChartCode) (b : Fin c.blocks) (j : ℕ) :
    Measurable (fun z : Ω × MosaicMarks => actualBlockPair c b (p.finite j z.1) (p.scale j) z.2 (F j c b)) := by
  convert (P967.readout_borel.2 c b (p.scale j) (F j c b) (hF j c b)).comp (stage_measurable hp j) using 1
  funext z
  rfl

theorem joint_measurable (hp : Hyp p) {F : LocalReaders} (hF : F.Borel) (c : FiniteChartCode) (j : ℕ) :
    Measurable (finiteJointAt p F c j) := by
  unfold finiteJointAt
  exact (primary_measurable hp j).prodMk ((Measurable.of_eval fun b =>
    pairAt_measurable hp hF c b j).prodMk (cutAt_measurable hp c j))

/-- Paths of the primary tree. -/
theorem primary_paths (hp : Hyp p) (c : FiniteChartCode) (bound : ℕ) (a : S12.Address) :
    P967.Held (finiteChartMeasure p c bound) fun j z =>
      P967.nodePath (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) a) := by
  have := hp.prob
  refine P967.held_chart p c bound (fun j ω => P967.nodePath
    (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a)) ?_
  refine P967.held_of_ae p.law _ (fun j => ?_) (fun ω => P967.nodePath ((p.limit ω).tree a)) ?_
  · exact P967.nodePath_continuous.measurable.comp ((P505.finitePrimary_measurable _ _ a).comp (hp.meas j))
  · filter_upwards [hp.labels] with ω hω
    exact (P967.nodePath_continuous.tendsto _).comp (hω a).2.2.2

theorem bad_measurable (hp : Hyp p)
    (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) (F : Finset S12.Address)
    (j : ℕ) : MeasurableSet (P1665.Bad p c bound o i a F j) := by
  have hs := stage_measurable hp j
  have hcut : Measurable fun z : Ω × MosaicMarks => P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a :=
    P967.nodePath_continuous.measurable.comp ((measurable_pi_apply a).comp ((measurable_pi_apply i).comp
      ((measurable_pi_apply o).comp (cutAt_measurable hp c j).snd.snd)))
  have hnode : ∀ b, Measurable fun z : Ω × MosaicMarks => P967.nodePath
      (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b) := fun b =>
    P967.nodePath_continuous.measurable.comp ((measurable_pi_apply b).comp
      (primary_measurable hp j))
  refine MeasurableSet.inter ?_ (P1115.event_measurable p c bound j (hp.meas j))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (MeasurableSet.const _).union (hs (P1665.stopped_measurable c (p.scale j) o i)).compl
  · exact (measurableSet_eq_fun hcut measurable_const).compl
  · have : {z : Ω × MosaicMarks | ∀ b ∈ F, P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.nodePath
      (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)} = ⋂ b ∈ F,
        {z | P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a = P967.nodePath
          (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)}ᶜ := by
      ext z; simp
    exact (congrArg MeasurableSet this).mpr
      (Finset.measurableSet_biInter F fun b _ => (measurableSet_eq_fun hcut (hnode b)).compl)

/-- All nodes of the cut but the roots of stopped terminals are nodes of the primary tree at finitely many addresses. -/
theorem cut_addresses (hp : Hyp p) (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address)
    (η : ℝ≥0∞) (hη : 0 < η) : ∃ F : Finset S12.Address, ∀ᶠ j in atTop,
      finiteChartMeasure p c bound j {z |
        (a ≠ [] ∨ ¬ P967.Stopped c (p.finite j z.1) (p.scale j) z.2 o i) ∧
        P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.restPath ∧
        ∀ b ∈ F, P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ≠ P967.nodePath
          (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)} ≤ η := by
  have pp : IsProbabilityMeasure p.law := hp.prob
  obtain ⟨ν, hν, hac, hle⟩ := P1665.chart_dominated p c bound
  let T : ℕ → Set (Ω × MosaicMarks) := fun N => ⋃ j ≥ N, P1665.Bad p c bound o i a (P1665.firsts N) j
  have hT : ∀ N, MeasurableSet (T N) := fun N =>
    MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => bad_measurable hp c bound o i a _ j
  have hanti : Antitone T := fun M N h z hz => by
    obtain ⟨j, hj, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨j, le_trans h hj, P1665.Bad.mono (P1665.firsts_mono h) hz⟩
  have hnull : ν (⋂ N, T N) = 0 := by
    refine hac (measure_mono_null (t := {z | ¬ ∃ N, ∀ j ≥ N, z ∉ P1665.Bad p c bound o i a (P1665.firsts N) j}) ?_ ?_)
    · rintro z hz ⟨N, hN⟩
      obtain ⟨j, hj, h⟩ := mem_iUnion₂.1 (mem_iInter.1 hz N)
      exact hN j hj h
    · refine ae_iff.1 ?_
      filter_upwards [hp.nice] with z k
      exact P1665.sample_good k.2 k.1 bound o i a
  have hlim : Tendsto (fun N => ν (T N)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop (fun N => (hT N).nullMeasurableSet) hanti ⟨0, measure_ne_top ν _⟩
  obtain ⟨N, hN⟩ := (hlim.eventually (Iic_mem_nhds hη)).exists
  refine ⟨P1665.firsts N, (eventually_ge_atTop N).mono fun j hj => ?_⟩
  have hE := P1115.event_measurable p c bound j (hp.meas j)
  calc _ = finiteChartMeasure p c bound j (P1665.Bad p c bound o i a (P1665.firsts N) j) := by
        unfold finiteChartMeasure
        rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE, P1665.Bad, inter_assoc, inter_self]
    _ ≤ ν (P1665.Bad p c bound o i a (P1665.firsts N) j) := hle j _
    _ ≤ ν (T N) := measure_mono (subset_iUnion₂_of_subset j hj subset_rfl)
    _ ≤ η := hN

/-- The roots of the stopped terminals. -/
theorem terminal_roots (hp : Hyp p) (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) :
    P967.Held (finiteChartMeasure p c bound) fun j z =>
      if P967.Stopped c (p.finite j z.1) (p.scale j) z.2 o i then
        P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i [] else P967.restPath := by
  intro η hη
  set L := (mosaicRequests c.key.requests).length
  have hθ : 0 < η / (L + 1) := ENNReal.div_pos hη.ne' (by finiteness)
  have key : ∀ n, ∃ K : Set S12.SidePath, IsCompact K ∧
      ∀ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) → t ≠ .start →
        ∀ j, finiteChartMeasure p c bound j {z | P1666.read c n (p.scale j) (p.finite j z.1, z.2) ∉ K} ≤ η / (L + 1) := by
    intro n
    by_cases h : ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
    · obtain ⟨b, t, hr, ht⟩ := h
      obtain ⟨K, hK, hj⟩ := ot_limit hp c bound (P1666.read c n) (P1666.read_measurable c n)
        (fun q m g hR => P1666.read_tendsto g hR hr ht) _ hθ
      exact ⟨K, hK, fun _ _ _ _ => hj⟩
    · exact ⟨∅, isCompact_empty, fun b t hr ht => absurd ⟨b, t, hr, ht⟩ h⟩
  choose K hK hj using key
  let B : Finset ℕ := (Finset.range L).filter fun n =>
    ∃ b t, (mosaicRequests c.key.requests)[n]? = some (.terminal b t) ∧ t ≠ .start
  refine ⟨{P967.restPath} ∪ ⋃ n ∈ B, K n, isCompact_singleton.union (B.isCompact_biUnion fun n _ => hK n),
    .of_forall fun j => ?_⟩
  refine (measure_mono (t := ⋃ n ∈ B, {z | P1666.read c n (p.scale j) (p.finite j z.1, z.2) ∉ K n}) fun z hz => ?_).trans
    ((measure_biUnion_finset_le B _).trans ((Finset.sum_le_sum fun n hn => ?_).trans (b := ∑ _n ∈ B, η / (L + 1)) ?_))
  · simp only [mem_ofPred_eq, mem_union, mem_singleton_iff, not_or, mem_iUnion, not_exists] at hz
    obtain ⟨hz1, hz2⟩ := hz
    split_ifs at hz1 hz2 with hs
    · obtain ⟨w, hw, ⟨b, t, hwr⟩, hl, he⟩ := hs
      obtain ⟨⟨r, n⟩, hrn, rfl⟩ := List.mem_map.1 hw
      have hr : (mosaicRequests c.key.requests)[n]? = some r := List.mem_zipIdx_iff_getElem?.1 hrn
      rw [P562.readMosaicPiece_request] at hwr
      subst hwr
      have ht : t ≠ .start := by rintro rfl; exact hl rfl
      have hB : n ∈ B := Finset.mem_filter.2 ⟨Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, b, t, hr, ht⟩
      refine mem_iUnion₂.2 ⟨n, hB, ?_⟩
      have := hz2 n hB
      rw [P1666.cut_entry, he] at this
      change P1666.read c n _ _ ∉ K n
      rw [P1666.read_eq hr]
      exact this
    · exact absurd rfl hz1
  · obtain ⟨-, b, t, hr, ht⟩ := Finset.mem_filter.1 hn
    exact hj n b t hr ht j
  · rw [Finset.sum_const, nsmul_eq_mul]
    have hB : (B.card : ℝ≥0∞) ≤ L + 1 := by
      have : B.card ≤ L := (Finset.card_filter_le _ _).trans (Finset.card_range L).le
      exact (Nat.cast_le.2 this).trans le_self_add
    exact (mul_le_mul_left hB _).trans (ENNReal.mul_div_cancel (by positivity) (by finiteness)).le

/-- Paths of the cut. -/
theorem cut_paths (hp : Hyp p) (c : FiniteChartCode) (bound : ℕ) (o : Option (Fin c.blocks)) (i : ℕ) (a : S12.Address) :
    P967.Held (finiteChartMeasure p c bound) fun j z =>
      P967.nodePath ((finiteChartCut c (p.finite j z.1) (p.scale j) z.2).2.2 o i a) := by
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  obtain ⟨F, hF⟩ := cut_addresses hp c bound o i a (η/2/2) hη4
  obtain ⟨R, hR, hR'⟩ := terminal_roots hp c bound o i (η/2/2) hη4
  have hθ : 0 < η / 2 / (F.card + 1) := ENNReal.div_pos hη2.ne' (by finiteness)
  choose S hS hS' using fun b => primary_paths hp c bound b _ hθ
  refine ⟨(⋃ b ∈ F, S b) ∪ (R ∪ {P967.restPath}), (F.isCompact_biUnion fun b _ => hS b).union
    (hR.union isCompact_singleton), ?_⟩
  filter_upwards [hF, hR', (Finset.eventually_all F).2 fun b _ => hS' b] with j g1 g2 g3
  refine (measure_mono (t := (⋃ b ∈ F, _) ∪ (_ ∪ _)) fun z hz => ?_).trans
    ((measure_union_le _ _).trans ((add_le_add ((measure_biUnion_finset_le F _).trans
      (Finset.sum_le_sum g3)) ((measure_union_le _ _).trans (add_le_add g1 g2))).trans ?_))
  · change P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a ∉ _ at hz
    simp only [mem_union, mem_iUnion, not_or, not_exists, mem_singleton_iff] at hz
    obtain ⟨hz1, hz2, hz3⟩ := hz
    by_cases hs : a ≠ [] ∨ ¬ P967.Stopped c (p.finite j z.1) (p.scale j) z.2 o i
    · by_cases hb : ∃ b ∈ F, P967.cutPath c (p.finite j z.1) (p.scale j) z.2 o i a = P967.nodePath
            (finitePrimary (p.finite j z.1) (p.scale j) (pairAreaUnit (p.scale j)) b)
      · obtain ⟨b, hbF, hb⟩ := hb
        left
        refine mem_iUnion₂.2 ⟨b, hbF, ?_⟩
        change P967.nodePath _ ∉ S b
        rw [← hb]
        exact hz1 b hbF
      · push Not at hb
        exact Or.inr (Or.inl ⟨hs, hz3, hb⟩)
    · push Not at hs
      obtain ⟨rfl, hs⟩ := hs
      right; right
      change (if _ then _ else _) ∉ R
      rw [ite_eq_left hs]
      exact hz2
  · rw [ENNReal.add_halves, Finset.sum_const, nsmul_eq_mul]
    have : (F.card : ℝ≥0∞) * (η / 2 / (F.card + 1)) ≤ η / 2 := by
      calc _ ≤ ((F.card : ℝ≥0∞) + 1) * (η / 2 / (F.card + 1)) := by gcongr; exact le_self_add
        _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
    exact (add_le_add this le_rfl).trans (ENNReal.add_halves η).le

end CriticalFK.P590
