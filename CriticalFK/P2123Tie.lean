import CriticalFK.P1192Transfer
import CriticalFK.P1192Plan
import CriticalFK.P560Reach
import CriticalFK.P551Final
import CriticalFK.P551Marking
import CriticalFK.K19Keys

/-! P2123: from almost every sample to almost every limit scale. A property which almost every sample has from some size on
is found, at almost every limit scale, together with everything that holds surely there. So a tie which almost no sample
shows cannot be forced by the scales. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2123
open I01 P564 P1192

theorem borel : BorelReads := ⟨CriticalFK.P551.BlockReadoutBorel_of, CriticalFK.P551.ChartCutBorel_of,
  CriticalFK.P551.ChartMarkingFinite_of⟩

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω} {c : FiniteChartCode} {bound : ℕ}

/-- Keys under which a set has conditional probability above 1/2 carry at most twice its mass. -/
theorem heavy_keys {α K : Type} [MeasurableSpace α] [Countable K] {ν : Measure α} [IsFiniteMeasure ν] {key : α → K}
    (hk : ∀ k, MeasurableSet {z | key z = k}) {A : Set α} :
    ν {z | 1/2 < (ProbabilityTheory.cond ν {w | key w = key z}) A} ≤ 2 * ν A := by
  let H : Set K := {k | 1/2 < (ProbabilityTheory.cond ν {w | key w = k}) A}
  have e1 := tsum_measure_preimage_singleton (μ := ν) (s := H) (Set.to_countable H) (f := key) fun y _ => hk y
  have e2 := tsum_measure_preimage_singleton (μ := ν.restrict A) (s := H) (Set.to_countable H) (f := key) fun y _ => hk y
  change ν (key ⁻¹' H) ≤ _
  rw [← e1]
  have h1 : ∀ k : H, ν (key ⁻¹' {k.1}) ≤ 2 * (ν.restrict A) (key ⁻¹' {k.1}) := by
    rintro ⟨k, hkH⟩
    have h2 : 1/2 < (ProbabilityTheory.cond ν {w | key w = k}) A := hkH
    rw [ProbabilityTheory.cond_apply (hk k)] at h2
    change ν {w | key w = k} ≤ 2 * (ν.restrict A) {w | key w = k}
    rw [Measure.restrict_apply (hk k)]
    have h0 : ν {w | key w = k} ≠ 0 := by
      intro h0
      rw [measure_mono_null inter_subset_left h0, mul_zero] at h2
      exact not_lt_zero h2
    have ht : ν {w | key w = k} ≠ ∞ := measure_ne_top _ _
    calc ν {w | key w = k} = 2 * (ν {w | key w = k} * (1/2)) := by
          rw [one_div, mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
      _ ≤ 2 * (ν {w | key w = k} * ((ν {w | key w = k})⁻¹ * ν ({w | key w = k} ∩ A))) := by gcongr
      _ = _ := by rw [← mul_assoc (ν _), ENNReal.mul_inv_cancel h0 ht, one_mul]
  calc _ ≤ ∑' k : H, 2 * (ν.restrict A) (key ⁻¹' {k.1}) := ENNReal.tsum_le_tsum h1
    _ = 2 * (ν.restrict A) (key ⁻¹' H) := by rw [ENNReal.tsum_mul_left, e2]
    _ ≤ 2 * (ν.restrict A) univ := by gcongr; exact subset_univ _
    _ = _ := by rw [Measure.restrict_apply_univ]

theorem null_keys {α K : Type} [MeasurableSpace α] [Countable K] {ν : Measure α} {key : α → K} :
    ν {z | ν {w | key w = key z} = 0} = 0 := by
  have : {z | ν {w | key w = key z} = 0} ⊆ ⋃ k : {k // ν {w | key w = k} = 0}, {w | key w = k.1} := fun z hz =>
    mem_iUnion.2 ⟨⟨key z, hz⟩, rfl⟩
  exact measure_mono_null this (measure_iUnion_null fun k => k.2)

/-- **No forced ties.** -/
theorem tie (h : IsBlockExtraction p F L) (hc : c.Separable) {Q : ℕ → ℕ → Set (Ω × MosaicMarks)}
    (hQ : ∀ r j, MeasurableSet (Q r j)) (hmono : ∀ r r' j, r ≤ r' → Q r j ⊆ Q r' j)
    (hae : ∀ᵐ z ∂limitChartMeasure p c bound, ∃ r, ∀ᶠ j in atTop, z ∈ Q r j) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), (∃ κ, AlongKeys p c bound s κ) →
      ∃ r, ∀ A : ℕ → Ω × MosaicMarks → Prop, Surely p c bound s A →
        ∃ᶠ j in atTop, ∃ z ∈ finiteChartEvent p c bound j, z ∈ Q r j ∧ A j z := by
  have hL := h.2.2.2
  have B := borel
  have i1 := P591.scales_nice.borel
  have i2 := P591.scales_nice.metric
  have i3 := P591.scales_nice.second
  have i4 := (P591.cut_nice c).borel
  have i5 := (P591.cut_nice c).metric
  have i6 := (P591.cut_nice c).second
  have i7 := (P591.input_nice).borel
  have i8 := (P591.input_nice).metric
  have i9 := (P591.input_nice).second
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have mf : ∀ j, Measurable (p.finite j) := fun j => (h.1.1.2.1 j).2.1
  have mt : Measurable fun ω => (p.limit ω).tree := h.1.1.2.2.1.2.1
  obtain ⟨e1, e2, e3, e4, -⟩ := hL.2.2 c bound
  have e2' : (p.law.prod mosaicMarkLaw) (stableChartEvent p c bound) ≠ ∞ := isFiniteMeasure_restrict.1 e2
  have jm : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
    P564.finiteJoint_measurable (mf j) (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
  have jM : Measurable fun z : Ω × MosaicMarks => (((p.limit z.1).tree, (fun b => L.actual c b z), L.cut c z) : BlockJoint c) :=
    (mt.comp measurable_fst).prodMk (Measurable.prodMk (Measurable.of_eval fun b => hL.1 c b) (hL.2.1 c))
  have hm := P1159.mass_tendsto jm jM e3 e2 e4
  let f : ℕ → Ω × MosaicMarks → ChartScales := fun j z => finiteScales c (p.finite j z.1) (p.scale j) z.2
  have hπ : Measurable fun e : BlockJoint c => e.2.2.1 := measurable_snd.snd.fst
  let π : C(BlockJoint c, ChartScales) := ⟨fun q => q.2.2.1, continuous_snd.snd.fst⟩
  have mG : ∀ j, Measurable (f j) := fun j => hπ.comp (jm j)
  have mF : Measurable fun z => (L.cut c z).1 := hπ.comp jM
  have hw := P560.weakLimit_map (Y := ChartScales) e4 π hπ
  have w1 : ∀ j, (finiteChartJoint p F c bound j).map π =
      ((p.law.prod mosaicMarkLaw).restrict (finiteChartEvent p c bound j)).map (f j) := fun j => Measure.map_map hπ (jm j)
  have w2 : (limitChartJoint p L c bound).map π =
      ((p.law.prod mosaicMarkLaw).restrict (stableChartEvent p c bound)).map (fun z => (L.cut c z).1) := Measure.map_map hπ jM
  simp only [w1, w2] at hw
  have hkey : ∀ j, Measurable (finiteKey p c j) := fun j => P564.finiteKey_measurable (mf j)
  have hk1 : ∀ j (k : RawChartKey c), MeasurableSet {z | finiteKey p c j z = k} := fun j k => hkey j (measurableSet_singleton k)
  have hE : ∀ j, NullMeasurableSet (finiteChartEvent p c bound j) (p.law.prod mosaicMarkLaw) := fun j => (B.marks Ω p h.1 c bound j).1
  have hrest : ∀ j (A : Set (Ω × MosaicMarks)), finiteChartMeasure p c bound j A =
      (p.law.prod mosaicMarkLaw) (A ∩ finiteChartEvent p c bound j) := fun j A => Measure.restrict_apply₀' (hE j)
  let Q' : ℕ → ℕ → ℕ → Set (Ω × MosaicMarks) := fun κ r j => if κ = 0 then {z | ValidKey p c bound j (finiteKey p c j z)} else
    {z | givenKey p c bound j (finiteKey p c j z) (Q r j)ᶜ ≤ 1/2}
  obtain ⟨ρ, hρ⟩ := P560.reach_ae e1 e2' (fun z hz => hz) hm mG mF hw (K := fun _ _ => univ) (Q := Q')
    (fun n => .of_forall fun z => .of_forall fun j => mem_univ _) (fun _ _ _ _ => subset_rfl) (fun κ ε hε => by
      by_cases hκ : κ = 0
      · subst hκ
        refine ⟨0, ?_⟩
        filter_upwards [(K19.bad_keys h hc bound).eventually_le_const hε] with j hj
        refine le_trans ?_ hj
        have h1 : finiteChartMeasure p c bound j {z | finiteChartMeasure p c bound j {w | finiteKey p c j w = finiteKey p c j z} = 0} = 0 := null_keys
        calc _ ≤ finiteChartMeasure p c bound j ({z | finiteChartMeasure p c bound j {w | finiteKey p c j w = finiteKey p c j z} = 0} ∪
              {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))}) := by
              rw [hrest]
              refine measure_mono fun z hz => ⟨?_, hz.1⟩
              by_contra hn
              simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hn
              exact hz.2 (by simpa [Q', ValidKey] using hn)
          _ ≤ _ := (measure_union_le _ _).trans (by rw [h1, zero_add])
      · obtain ⟨r, hr⟩ := P560.mass_of_ae e1 e2' (fun z hz => hz) hm hQ hmono hae (ε / 2) (ENNReal.half_pos hε.ne')
        refine ⟨r, ?_⟩
        filter_upwards [hr] with j hj
        have := e3 j
        have h1 := heavy_keys (ν := finiteChartMeasure p c bound j) (key := finiteKey p c j) (A := (Q r j)ᶜ) (hk1 j)
        calc _ ≤ finiteChartMeasure p c bound j {z | 1/2 < givenKey p c bound j (finiteKey p c j z) (Q r j)ᶜ} := by
              rw [hrest]
              refine measure_mono fun z hz => ⟨?_, hz.1⟩
              have := hz.2
              simp only [Q', ite_eq_right hκ, mem_ofPred_eq, not_le] at this
              exact this
          _ ≤ 2 * finiteChartMeasure p c bound j (Q r j)ᶜ := h1
          _ ≤ 2 * (ε / 2) := by
              rw [hrest]
              gcongr
              exact le_trans (measure_mono (fun z (hz : z ∈ (Q r j)ᶜ ∩ finiteChartEvent p c bound j) => (⟨hz.2, hz.1⟩ : z ∈ finiteChartEvent p c bound j \ Q r j))) hj
          _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num))
  have hR : MeasurableSet (⋃ i, P560.reach f (finiteChartEvent p c bound) (fun _ _ => univ) Q' (ρ i)) :=
    .iUnion fun i => (P560.reach_closed _ _ _ _ _).measurableSet
  refine ((ae_map_iff mF.aemeasurable hR).2 hρ).mono fun s hs hκ => ?_
  obtain ⟨κ₀, hκ₀⟩ := hκ
  obtain ⟨i, hs⟩ := mem_iUnion.1 hs
  obtain ⟨J, w, hJ, hw, hq, hlim⟩ := P560.reach_seq hs
  refine ⟨ρ i 1, fun A hA => ?_⟩
  -- one sequence of keys which passes through the good samples
  let κ : ℕ → RawChartKey c := fun j => if hj : ∃ n, J n = j then finiteKey p c j (w hj.choose) else κ₀ j
  have late : ∀ R : ℕ → Prop, (∀ᶠ n in atTop, R n) → ∀ᶠ j in atTop, ∀ hj : ∃ n, J n = j, R hj.choose := by
    intro R hR
    obtain ⟨N, hN⟩ := eventually_atTop.1 hR
    obtain ⟨M, hM⟩ := ((Finset.range N).image J).bddAbove
    filter_upwards [eventually_gt_atTop M] with j hj hj'
    refine hN _ (not_lt.1 fun hlt => ?_)
    have h1 := hM (Finset.mem_coe.2 (Finset.mem_image_of_mem J (Finset.mem_range.2 hlt)))
    rw [hj'.choose_spec] at h1
    omega
  have hκA : AlongKeys p c bound s κ := by
    constructor
    · filter_upwards [hκ₀.1, late _ (hq 0)] with j h1 h2
      by_cases hj : ∃ n, J n = j
      · have h3 := h2 hj
        rw [hj.choose_spec] at h3
        have h4 : ValidKey p c bound j (finiteKey p c j (w hj.choose)) := h3
        simpa only [κ, dite_eq_left hj] using h4
      · simpa only [κ, dite_eq_right hj] using h1
    · intro U hU
      change ∀ᶠ j in atTop, keyScales c (p.scale j) (κ j) ∈ U
      filter_upwards [hκ₀.2 hU, late _ (hlim hU)] with j h1 h2
      by_cases hj : ∃ n, J n = j
      · have h3 : f (J hj.choose) (w hj.choose) ∈ U := h2 hj
        have h4 := (hw hj.choose).1
        simp only [f] at h3
        rw [hj.choose_spec] at h3 h4
        simp only [κ, dite_eq_left hj]
        rw [key_scales hc h4]
        exact h3
      · simp only [κ, dite_eq_right hj]
        exact h1
  have h1 := (hA κ hκA).eventually_lt_const (show (0 : ℝ≥0∞) < 1/4 by norm_num)
  rw [frequently_atTop]
  intro N
  obtain ⟨n, h2, h3⟩ := ((hJ.eventually (((h1.and hκA.1).and (late _ (hq 1))).and (eventually_ge_atTop N))).and
    (eventually_ge_atTop 0)).exists
  obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := h2
  refine ⟨J n, g4, ?_⟩
  have hj : ∃ n', J n' = J n := ⟨n, rfl⟩
  have g3 := g3 hj
  rw [hj.choose_spec] at g3
  have eκ : κ (J n) = finiteKey p c (J n) (w hj.choose) := by simp only [κ, dite_eq_left hj]
  simp only [Q', one_ne_zero, ite_false, mem_ofPred_eq] at g3
  rw [← eκ] at g3
  have := e3 (J n)
  set G := givenKey p c bound (J n) (κ (J n)) with hG
  have hpG : IsProbabilityMeasure G := ProbabilityTheory.cond_isProbabilityMeasure g2.1
  have h5 : ∀ᵐ z ∂G, z ∈ finiteChartEvent p c bound (J n) :=
    ProbabilityTheory.cond_absolutelyContinuous.ae_le (ae_restrict_mem₀ (hE _))
  by_contra hcon
  push Not at hcon
  have h6 : (univ : Set (Ω × MosaicMarks)) ⊆ {z | ¬ z ∈ finiteChartEvent p c bound (J n)} ∪ (Q (ρ i 1) (J n))ᶜ ∪ {z | ¬ A (J n) z} := by
    intro z _
    by_cases z1 : z ∈ finiteChartEvent p c bound (J n)
    · by_cases z2 : z ∈ Q (ρ i 1) (J n)
      · exact .inr (hcon z z1 z2)
      · exact .inl (.inr z2)
    · exact .inl (.inl z1)
  have h7 : G univ ≤ 0 + 1/2 + 1/4 := by
    refine (measure_mono h6).trans ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ?_ g3)) g1.le))
    exact (ae_iff.1 h5).le
  rw [measure_univ] at h7
  have h8 : (0 + 1/2 + 1/4 : ℝ≥0∞) < 1 := by
    rw [zero_add, ← ENNReal.toReal_lt_toReal (by finiteness) (by norm_num), ENNReal.toReal_add (by norm_num) (by norm_num)]
    norm_num
  exact absurd h7 (not_le.2 h8)

end CriticalFK.P2123
#print axioms CriticalFK.P2123.tie
