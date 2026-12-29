import CriticalFK.P2126Defs
import CriticalFK.P563Topology
import CriticalFK.P1295Limit
import CriticalFK.K19Keys

/-! P2126: from rare events at every size to almost every limit scale. If an event holds surely, given one key along s, for all s of a set T,
and its probability at every size is small, then T has no mass under the law of the limit scales. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

/-- If an event has probability at least one half given every value of a set, this set of values costs at most twice the event. -/
theorem half_le {Z K : Type*} [MeasurableSpace Z] [MeasurableSpace K] [Countable K] [MeasurableSingletonClass K] {μ : Measure Z}
    [IsFiniteMeasure μ] {q : Z → K} (hq : Measurable q) {O : Set K} {A : Set Z}
    (h : ∀ κ ∈ O, μ {z | q z = κ} ≠ 0 ∧ μ[|{z | q z = κ}] Aᶜ ≤ 1 / 2) : μ {z | q z ∈ O} ≤ 2 * μ A := by
  let A' := toMeasurable μ A
  have hs : ∀ κ, MeasurableSet {z | q z = κ} := fun κ => hq (measurableSet_singleton κ)
  have one : ∀ κ ∈ O, μ {z | q z = κ} ≤ 2 * μ ({z | q z = κ} ∩ A') := by
    intro κ hκ
    obtain ⟨h0,h1⟩ := h κ hκ
    have : IsProbabilityMeasure μ[|{z | q z = κ}] := cond_isProbabilityMeasure h0
    have h2 : (1:ℝ≥0∞) ≤ μ[|{z | q z = κ}] A' + 1 / 2 := by
      calc (1:ℝ≥0∞) = μ[|{z | q z = κ}] univ := measure_univ.symm
        _ ≤ μ[|{z | q z = κ}] (A' ∪ Aᶜ) := measure_mono fun z _ => by
            by_cases hz : z ∈ A
            · exact .inl (subset_toMeasurable _ _ hz)
            · exact .inr hz
        _ ≤ _ := (measure_union_le _ _).trans (add_le_add le_rfl h1)
    have h3 : (1:ℝ≥0∞) / 2 ≤ μ[|{z | q z = κ}] A' := by
      have := tsub_le_iff_right.2 h2
      rwa [ENNReal.sub_half ENNReal.one_ne_top] at this
    rw [cond_apply (hs κ)] at h3
    have ht : μ {z | q z = κ} ≠ ∞ := measure_ne_top _ _
    calc μ {z | q z = κ} = 2 * (μ {z | q z = κ} * (1 / 2)) := by
          rw [mul_left_comm, ENNReal.mul_div_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 2 * (μ {z | q z = κ} * ((μ {z | q z = κ})⁻¹ * μ ({z | q z = κ} ∩ A'))) := by gcongr
      _ = _ := by rw [← mul_assoc (μ {z | q z = κ}), ENNReal.mul_inv_cancel h0 ht, one_mul]
  have hU : {z | q z ∈ O} = ⋃ κ : O, {z | q z = κ} := by ext z; simp
  have hd : Pairwise (Function.onFun Disjoint fun κ : O => {z | q z = κ}) := fun a b hab =>
    disjoint_left.2 fun z hz hz' => hab (Subtype.ext (hz.symm.trans hz'))
  rw [hU, measure_iUnion hd fun κ => hs κ]
  calc ∑' κ : O, μ {z | q z = κ} ≤ ∑' κ : O, 2 * μ ({z | q z = κ} ∩ A') := ENNReal.tsum_le_tsum fun κ => one κ κ.2
    _ = 2 * μ (⋃ κ : O, {z | q z = κ} ∩ A') := by
        rw [ENNReal.tsum_mul_left, measure_iUnion (fun a b hab => (hd hab).mono inter_subset_left inter_subset_left)
          fun κ => (hs κ).inter (measurableSet_toMeasurable _ _)]
    _ ≤ 2 * μ A := by
        rw [← measure_toMeasurable A]
        gcongr
        exact iUnion_subset fun κ => inter_subset_right

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode}

/-- Law of the limit scales. -/
def scaleLaw (p : PrimaryData Ω) (L : BlockLimits Ω) (c : FiniteChartCode) (bound : ℕ) : Measure ChartScales :=
  (limitChartMeasure p c bound).map fun z => (L.cut c z).1

def keyLaw (p : PrimaryData Ω) (c : FiniteChartCode) (bound j : ℕ) : Measure ChartScales :=
  (finiteChartMeasure p c bound j).map fun z => keyScales c (p.scale j) (finiteKey p c j z)

theorem finite_law (h : IsBlockExtraction p F L) (c : FiniteChartCode) (bound j : ℕ) : IsFiniteMeasure (finiteChartMeasure p c bound j) :=
  (h.2.2.2.2.2 c bound).2.2.1 j

theorem key_map (h : IsBlockExtraction p F L) (c : FiniteChartCode) (j : ℕ) :
    Measurable fun z => keyScales c (p.scale j) (finiteKey p c j z) :=
  (measurable_of_countable fun k => keyScales c (p.scale j) k).comp (finiteKey_measurable (h.1.1.2.1 j).2.1)

/-- The scales of the keys converge in law to the limit scales. -/
theorem scales_weak (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) :
    S03.WeakLimit (keyLaw p c bound) (scaleLaw p L c bound) := by
  obtain ⟨hactual,hcut,hjoint⟩ := h.2.2.2
  obtain ⟨-,hfinL,hfin,hweak,-⟩ := hjoint c bound
  have hcm : Measurable fun z => (L.cut c z).1 := measurable_fst.comp (hcut c)
  refine ⟨fun j => ?_,?_,fun f => ?_⟩
  · have := hfin j; unfold keyLaw; infer_instance
  · unfold scaleLaw; infer_instance
  have hread : Continuous fun e : BlockJoint c => e.2.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hreadm : Measurable fun e : BlockJoint c => e.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have hf : Measurable f := f.continuous.measurable
  let φ : BlockJoint c →ᵇ ℝ := f.compContinuous ⟨_,hread⟩
  have hφ : Measurable φ := hf.comp hreadm
  have hlimM : Measurable fun z : Ω × MosaicMarks => ((p.limit z.1).tree,(fun b => L.actual c b z),L.cut c z) :=
    (h.1.1.2.2.1.2.1.comp measurable_fst).prodMk ((measurable_pi_iff.2 (hactual c)).prodMk (hcut c))
  have e1 : ∫ e, φ e ∂limitChartJoint p L c bound = ∫ s, f s ∂scaleLaw p L c bound := by
    rw [scaleLaw, integral_map hcm.aemeasurable hf.aestronglyMeasurable]
    exact integral_map hlimM.aemeasurable hφ.aestronglyMeasurable
  have e2 : ∀ j, ∫ e, φ e ∂finiteChartJoint p F c bound j = ∫ s, f s ∂keyLaw p c bound j := by
    intro j
    have hm : Measurable (finiteJointAt p F c j) :=
      finiteJoint_measurable (h.1.1.2.1 j).2.1 (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
    rw [keyLaw, integral_map (key_map h c j).aemeasurable hf.aestronglyMeasurable]
    refine (integral_map hm.aemeasurable hφ.aestronglyMeasurable).trans (integral_congr_ae ?_)
    filter_upwards [ae_restrict_mem₀ (B.marks Ω p h.1 c bound j).1] with z hz
    exact congrArg f (key_scales hc hz).symm
  have := hweak.2.2 φ
  rw [e1] at this
  exact this.congr e2

/-- Valid keys carry almost all mass. -/
theorem key_mass (c : FiniteChartCode) (bound j : ℕ) (O : Set ChartScales) :
    finiteChartMeasure p c bound j {z | keyScales c (p.scale j) (finiteKey p c j z) ∈ O} ≤
      finiteChartMeasure p c bound j {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))} +
        finiteChartMeasure p c bound j {z | finiteKey p c j z ∈ {κ | ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ O}} := by
  have h0 : finiteChartMeasure p c bound j {z | finiteChartMeasure p c bound j {w | finiteKey p c j w = finiteKey p c j z} = 0} = 0 := by
    refine measure_mono_null (t := ⋃ κ : {κ // finiteChartMeasure p c bound j {w | finiteKey p c j w = κ} = 0},
      {w | finiteKey p c j w = κ.1}) (fun z hz => mem_iUnion.2 ⟨⟨_,hz⟩,rfl⟩) (measure_iUnion_null fun κ => κ.2)
  calc _ ≤ finiteChartMeasure p c bound j (({z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))} ∪
        {z | finiteKey p c j z ∈ {κ | ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ O}}) ∪
          {z | finiteChartMeasure p c bound j {w | finiteKey p c j w = finiteKey p c j z} = 0}) := measure_mono fun z hz => by
        by_cases h1 : KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z)
        · by_cases h2 : finiteChartMeasure p c bound j {w | finiteKey p c j w = finiteKey p c j z} = 0
          · exact .inr h2
          · exact .inl (.inr ⟨⟨h2,h1⟩,hz⟩)
        · exact .inl (.inl h1)
    _ ≤ _ := (measure_union_le _ _).trans (by rw [h0, add_zero]; exact measure_union_le _ _)

/-- Close to almost every limit scale there are valid keys at all large sizes. -/
theorem keys_ae (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) :
    ∀ᵐ s ∂scaleLaw p L c bound, ∀ U ∈ 𝓝 s, ∀ᶠ j in atTop, ∃ κ, ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ U := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun s hs => ?_
  simp only [mem_ofPred_eq, not_forall] at hs
  obtain ⟨U,hU,hj⟩ := hs
  obtain ⟨V,hVU,hV,hsV⟩ := mem_nhds_iff.1 hU
  refine ⟨V,mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hsV),?_⟩
  by_contra hne
  have hpos : 0 < scaleLaw p L c bound V := pos_iff_ne_zero.2 hne
  obtain ⟨ε,hε0,hε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  have hbig : ∀ᶠ j in atTop, (ε:ℝ≥0∞) < keyLaw p c bound j V := by
    by_contra hcon
    -- along a subsequence the masses are at most ε
    obtain ⟨φ,hφ,hφ'⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
    have hw := scales_weak h hc B bound
    have hw' : S03.WeakLimit (fun n => keyLaw p c bound (φ n)) (scaleLaw p L c bound) :=
      ⟨fun n => hw.1 _,hw.2.1,fun f => (hw.2.2 f).comp hφ.tendsto_atTop⟩
    exact absurd (P1295.open_le hw' hV ENNReal.coe_ne_top (.of_forall fun n => not_lt.1 (hφ' n))) (not_le.2 hε)
  have ht := K19.bad_keys h hc bound
  refine hj ?_
  filter_upwards [hbig, ht.eventually (gt_mem_nhds hε0)] with j h1 h2
  by_contra hno
  rw [keyLaw, Measure.map_apply (key_map h c j) hV.measurableSet] at h1
  have h3 := h1.trans_le (key_mass c bound j V)
  have h4 : {z | finiteKey p c j z ∈ {κ | ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ V}} = ∅ :=
    eq_empty_of_forall_notMem fun z hz => hno ⟨_,hz.1,hVU hz.2⟩
  rw [h4, measure_empty, add_zero] at h3
  exact lt_asymm h2 h3

/-- **Rare events are not sure**, with a bound. -/
theorem rare_bound (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) {T : Set ChartScales}
    {A : ℕ → Ω × MosaicMarks → Prop} (hT : ∀ s ∈ T, Surely p c bound s A) {β : ℝ≥0∞} (hβ : β < ∞)
    (hA : ∀ᶠ j in atTop, finiteChartMeasure p c bound j {z | A j z} ≤ β) {ε : ℝ} (hε : 0 < ε) :
    scaleLaw p L c bound T ≤ 2 * β + ENNReal.ofReal ε := by
  let O : ℕ → Set ChartScales := fun J => {s | ∃ U, IsOpen U ∧ s ∈ U ∧ ∀ j ≥ J, ∀ κ, ValidKey p c bound j κ →
    keyScales c (p.scale j) κ ∈ U → givenKey p c bound j κ {z | ¬ A j z} ≤ 1 / 2}
  have hO : ∀ J, IsOpen (O J) := fun J => isOpen_iff_mem_nhds.2 fun s ⟨U,h1,h2,h3⟩ =>
    mem_of_superset (h1.mem_nhds h2) fun s' hs' => ⟨U,h1,hs',h3⟩
  have hmono : Monotone O := fun J J' hJ s ⟨U,h1,h2,h3⟩ => ⟨U,h1,h2,fun j hj => h3 j (hJ.trans hj)⟩
  have mass : ∀ J, scaleLaw p L c bound (O J) ≤ 2 * β + ENNReal.ofReal ε := by
    intro J
    refine P1295.open_le (scales_weak h hc B bound) (hO J) (by finiteness) ?_
    have hε' : (0:ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.2 hε
    filter_upwards [hA, (K19.bad_keys h hc bound).eventually (gt_mem_nhds hε'), eventually_ge_atTop J] with j h1 h2 h3
    have hfin := finite_law h c bound j
    rw [keyLaw, Measure.map_apply (key_map h c j) (hO J).measurableSet, add_comm]
    refine (key_mass c bound j _).trans (add_le_add h2.le ?_)
    refine (half_le (finiteKey_measurable (h.1.1.2.1 j).2.1) (A := {z | A j z}) ?_).trans (by gcongr)
    rintro κ ⟨hv,U,u1,u2,u3⟩
    exact ⟨hv.1,u3 j h3 κ hv u2⟩
  -- typical points of T lie in the open sets
  have cover : ∀ s ∈ T, (∀ U ∈ 𝓝 s, ∀ᶠ j in atTop, ∃ κ, ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ U) →
      s ∈ ⋃ J, O J := by
    intro s hs hk
    obtain ⟨V,hV⟩ := (𝓝 s).exists_antitone_basis
    by_contra hno
    have hbad : ∀ n, ∃ᶠ j in atTop, ∃ κ, ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ V n ∧
        1 / 2 < givenKey p c bound j κ {z | ¬ A j z} := by
      intro n
      refine frequently_atTop.2 fun J => ?_
      by_contra hcon
      push Not at hcon
      refine hno (mem_iUnion.2 ⟨J,interior (V n),isOpen_interior,mem_interior_iff_mem_nhds.2 (hV.1.mem_of_mem trivial),
        fun j hj κ h1 h2 => hcon j hj κ h1 (interior_subset h2)⟩)
    obtain ⟨φ,hφ,hφ'⟩ := extraction_forall_of_frequently hbad
    choose κ1 k1 k2 k3 using hφ'
    -- a full sequence of keys
    have hbase : ∀ n, ∀ᶠ j in atTop, ∃ κ, ValidKey p c bound j κ ∧ keyScales c (p.scale j) κ ∈ V n := fun n =>
      hk _ (hV.1.mem_of_mem trivial)
    choose J0 hJ0 using fun n => eventually_atTop.1 (hbase n)
    let good : ℕ → ℕ → Prop := fun j n => J0 n ≤ j
    let N : ℕ → ℕ := fun j => Nat.findGreatest (good j) j
    let κ0 : ℕ → RawChartKey c := fun j => if hj : J0 (N j) ≤ j then (hJ0 (N j) j hj).choose else finiteKey p c j
      (Classical.choice (by
        have : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
        exact ⟨(nonempty_of_isProbabilityMeasure p.law).some,(fun _ => 0,[])⟩))
    have hN : ∀ n, ∀ᶠ j in atTop, n ≤ N j ∧ J0 (N j) ≤ j := by
      intro n
      filter_upwards [eventually_ge_atTop n, eventually_ge_atTop (J0 n)] with j h1 h2
      exact ⟨Nat.le_findGreatest h1 h2,Nat.findGreatest_spec (P := good j) h1 h2⟩
    have hκ0 : ∀ n, ∀ᶠ j in atTop, ValidKey p c bound j (κ0 j) ∧ keyScales c (p.scale j) (κ0 j) ∈ V n := by
      intro n
      filter_upwards [hN n] with j ⟨h1,h2⟩
      have := (hJ0 (N j) j h2).choose_spec
      simp only [κ0, h2, dite_true]
      exact ⟨this.1,hV.2 h1 this.2⟩
    let κ : ℕ → RawChartKey c := fun j => if hj : ∃ n, φ n = j then κ1 hj.choose else κ0 j
    have hκφ : ∀ n, κ (φ n) = κ1 n := by
      intro n
      have hj : ∃ m, φ m = φ n := ⟨n,rfl⟩
      have e : hj.choose = n := hφ.injective hj.choose_spec
      simp only [κ, hj, dite_true, e]
    have halong : AlongKeys p c bound s κ := by
      have key : ∀ n, ∀ᶠ j in atTop, ValidKey p c bound j (κ j) ∧ keyScales c (p.scale j) (κ j) ∈ V n := by
        intro n
        filter_upwards [hκ0 n, eventually_ge_atTop (φ n)] with j h1 h2
        by_cases hj : ∃ m, φ m = j
        · obtain ⟨m,rfl⟩ := hj
          rw [hκφ]
          exact ⟨k1 m,hV.2 (hφ.le_iff_le.1 h2) (k2 m)⟩
        · simp only [κ, hj, dite_false]; exact h1
      refine ⟨(key 0).mono fun j hj => hj.1,?_⟩
      exact hV.1.tendsto_right_iff.2 fun n _ => (key n).mono fun j hj => hj.2
    have h1 := ((hT s hs κ halong).comp hφ.tendsto_atTop).eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 / 2 by norm_num))
    obtain ⟨n,hn⟩ := h1.exists
    simp only [Function.comp_apply, hκφ] at hn
    exact lt_asymm hn (k3 n)
  have hsub : scaleLaw p L c bound T ≤ scaleLaw p L c bound (⋃ J, O J) := by
    refine measure_mono_ae ?_
    filter_upwards [keys_ae h hc B bound] with s hk hs
    exact cover s hs hk
  refine hsub.trans ?_
  rw [hmono.measure_iUnion]
  exact iSup_le mass

/-- **Rare events are not sure.** -/
theorem rare_null (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ) {T : Set ChartScales}
    {A : ℝ → ℕ → Ω × MosaicMarks → Prop} (hT : ∀ s ∈ T, ∀ ε : ℝ, 0 < ε → Surely p c bound s (A ε)) {C : ℝ≥0∞} (hC : C < ∞)
    (hA : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, finiteChartMeasure p c bound j {z | A ε j z} ≤ C * ENNReal.ofReal ε) :
    ∀ᵐ s ∂scaleLaw p L c bound, s ∉ T := by
  have hl : Tendsto (fun ε : ℝ => 2 * (C * ENNReal.ofReal ε) + ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
    have e0 : Tendsto (fun ε : ℝ => ENNReal.ofReal ε) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [ENNReal.ofReal_zero] at this
    have e1 := ENNReal.Tendsto.const_mul (a := 2) (ENNReal.Tendsto.const_mul (a := C) e0 (.inr hC.ne)) (.inr (by norm_num))
    simpa using e1.add e0
  refine measure_eq_zero_iff_ae_notMem.1 (le_antisymm (ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun ε hε => ?_)) zero_le)
  exact rare_bound h hc B bound (fun s hs => hT s hs ε hε) (by finiteness) (hA ε hε) hε

#print axioms rare_null
end CriticalFK.P2126
