import CriticalFK.P2122Open
import CriticalFK.P1192Transfer
import CriticalFK.P1192Defs
import CriticalFK.K19Keys
import CriticalFK.P551Marking
import CriticalFK.P967Disks

/-! P2122, the transfer tool. A measurable reading Q of the finite samples, which stays away from 0 at almost
every sample where the chart is stable, does not tend to 0 along keys, for almost every limit scale. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2122
open I01 P564 P1192

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
  {c : FiniteChartCode}

/-- The mass of the event outside of the stable event tends to 0. -/
theorem unstable_mass (h : IsBlockExtraction p F L) (B : BorelReads) (bound : ℕ) :
    Tendsto (fun j => (p.law.prod mosaicMarkLaw) (finiteChartEvent p c bound j \ stableChartEvent p c bound))
      atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  obtain ⟨hactual,hcut,hjoint⟩ := h.2.2.2
  obtain ⟨hst,hfinL,hfin,hweak,-⟩ := hjoint c bound
  set W := p.law.prod mosaicMarkLaw with hW
  set S := stableChartEvent p c bound
  let E := finiteChartEvent p c bound
  have hE : ∀ j, NullMeasurableSet (E j) W := fun j => (B.marks Ω p h.1 c bound j).1
  have hbox := box_finite (p := p) c bound
  have hSb : S ⊆ box c bound := fun z hz => event_box (Eventually.exists (f := atTop) hz).choose_spec
  have fE : ∀ j, W (E j) ≠ ∞ := fun j => ((measure_mono event_box).trans_lt hbox).ne
  have fS : W S ≠ ∞ := ((measure_mono hSb).trans_lt hbox).ne
  -- total masses
  have h1 : Tendsto (fun j => W (E j)) atTop (𝓝 (W S)) := by
    have h2 := hweak.2.2 (BoundedContinuousFunction.const _ 1)
    have hlimM : Measurable fun z : Ω × MosaicMarks => ((p.limit z.1).tree,(fun b => L.actual c b z),L.cut c z) :=
      (h.1.1.2.2.1.2.1.comp measurable_fst).prodMk ((measurable_pi_iff.2 (hactual c)).prodMk (hcut c))
    have hm : ∀ j, Measurable (finiteJointAt p F c j) := fun j =>
      finiteJoint_measurable (h.1.1.2.1 j).2.1 (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
    have e1 : ∀ j, (finiteChartJoint p F c bound j).real univ = (W (E j)).toReal := fun j => by
      rw [Measure.real, show finiteChartJoint p F c bound j = (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) from rfl,
        Measure.map_apply (hm j) .univ, preimage_univ, finiteChartMeasure, Measure.restrict_apply_univ]
    have e2 : (limitChartJoint p L c bound).real univ = (W S).toReal := by
      rw [Measure.real, limitChartJoint, Measure.map_apply hlimM .univ, preimage_univ, limitChartMeasure,
        Measure.restrict_apply_univ]
    simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one, e1, e2] at h2
    exact (ENNReal.tendsto_toReal_iff fE fS).1 h2
  -- the stable part
  have h3 : Tendsto (fun j => W (E j ∩ S)) atTop (𝓝 (W S)) := by
    let I : ℕ → Set (Ω × MosaicMarks) := fun N => ⋂ j, ⋂ _ : N ≤ j, E j
    have hI : Monotone I := fun N M hNM z hz => mem_iInter₂.2 fun j hj => mem_iInter₂.1 hz j (hNM.trans hj)
    have hU : ⋃ N, I N = S := by
      ext z
      simp only [I, mem_iUnion, mem_iInter]
      exact eventually_atTop.symm
    have h4 : Tendsto (fun N => W (I N)) atTop (𝓝 (W S)) := hU ▸ tendsto_measure_iUnion_atTop hI
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h4 tendsto_const_nhds (fun j => measure_mono fun z hz => ?_)
      fun j => measure_mono inter_subset_right
    exact ⟨mem_iInter₂.1 hz j le_rfl,hU ▸ mem_iUnion.2 ⟨j,hz⟩⟩
  have h5 := ENNReal.Tendsto.sub h1 h3 (.inl fS)
  rw [tsub_self] at h5
  refine h5.congr fun j => ?_
  have h6 := measure_inter_add_sdiff₀ (E j) (hst : NullMeasurableSet S W)
  exact (ENNReal.eq_sub_of_add_eq ((measure_mono inter_subset_left).trans_lt (fE j).lt_top).ne (by rw [add_comm]; exact h6)).symm

/-- **The tool.** -/
theorem apart (h : IsBlockExtraction p F L) (hc : c.Separable) (B : BorelReads) (bound : ℕ)
    {Q : ℕ → Ω × MosaicMarks → ℝ} (hQ : ∀ j, Measurable (Q j))
    (hω : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, z ∈ stableChartEvent p c bound → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ ≤ Q j z) :
    ∀ᵐ s ∂(limitChartMeasure p c bound).map (fun z => (L.cut c z).1), ∀ κ, AlongKeys p c bound s κ →
      ∃ ε : ℝ, 0 < ε ∧ ¬ Surely p c bound s fun j z => Q j z < ε := by
  have hprob : IsProbabilityMeasure p.law := h.1.1.2.2.1.1
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hunst := unstable_mass (c := c) h B bound
  have hatyp := K19.bad_keys h hc bound
  obtain ⟨hactual,hcut,hjoint⟩ := h.2.2.2
  obtain ⟨hst,hfinL,hfin,hweak,-⟩ := hjoint c bound
  set W := p.law.prod mosaicMarkLaw with hW
  set S := stableChartEvent p c bound with hS
  let E := finiteChartEvent p c bound
  let ν := (limitChartMeasure p c bound).map (fun z => (L.cut c z).1)
  have hbox := box_finite (p := p) c bound
  have hSb : S ⊆ box c bound := fun z hz => event_box (Eventually.exists (f := atTop) hz).choose_spec
  have fS : W S ≠ ∞ := ((measure_mono hSb).trans_lt hbox).ne
  have hk : ∀ j, Measurable (finiteKey p c j) := fun j => finiteKey_measurable (h.1.1.2.1 j).2.1
  have hks : ∀ j, Measurable (keyScales c (p.scale j)) := fun j => measurable_of_countable _
  let μ : ℕ → Measure ChartScales := fun j => (finiteChartMeasure p c bound j).map fun z => keyScales c (p.scale j) (finiteKey p c j z)
  have hcutm : Measurable fun z => (L.cut c z).1 := measurable_fst.comp (hcut c)
  have hν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hμ : ∀ j, IsFiniteMeasure (μ j) := fun j => have := hfin j; Measure.isFiniteMeasure_map _ _
  -- weak limit of the scales
  have hlim : ∀ f : ChartScales →ᵇ ℝ, Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂ν)) := by
    intro f
    have hread : Continuous fun e : BlockJoint c => e.2.2.1 :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have hreadm : Measurable fun e : BlockJoint c => e.2.2.1 :=
      measurable_fst.comp (measurable_snd.comp measurable_snd)
    have h1 := hweak.2.2 (f.compContinuous ⟨_,hread⟩)
    have hlimM : Measurable fun z : Ω × MosaicMarks => ((p.limit z.1).tree,(fun b => L.actual c b z),L.cut c z) :=
      (h.1.1.2.2.1.2.1.comp measurable_fst).prodMk ((measurable_pi_iff.2 (hactual c)).prodMk (hcut c))
    have hfm : AEStronglyMeasurable (fun e : BlockJoint c => f e.2.2.1) (limitChartJoint p L c bound) :=
      (f.continuous.measurable.comp hreadm).aestronglyMeasurable
    have e2 : ∫ e, f e.2.2.1 ∂limitChartJoint p L c bound = ∫ x, f x ∂ν := by
      have e3 := integral_map (μ := limitChartMeasure p c bound) (f := fun e : BlockJoint c => f e.2.2.1) hlimM.aemeasurable
        (f.continuous.measurable.comp hreadm).aestronglyMeasurable
      rw [limitChartJoint, e3, integral_map hcutm.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have e1 : ∀ j, ∫ e, f e.2.2.1 ∂finiteChartJoint p F c bound j = ∫ x, f x ∂μ j := fun j => by
      have hm : Measurable (finiteJointAt p F c j) :=
        finiteJoint_measurable (h.1.1.2.1 j).2.1 (h.1.1.2.1 j).1 CriticalFK.P505.FiniteFanRealization_of B.block B.cut h.2.1.1
      have e3 := integral_map (μ := finiteChartMeasure p c bound j) (f := fun e : BlockJoint c => f e.2.2.1) hm.aemeasurable
        (f.continuous.measurable.comp hreadm).aestronglyMeasurable
      rw [show finiteChartJoint p F c bound j = (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) from rfl,
        e3, show ∫ x, f x ∂μ j = _ from
          integral_map ((hks j).comp (hk j)).aemeasurable f.continuous.measurable.aestronglyMeasurable]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem₀ (B.marks Ω p h.1 c bound j).1] with z hz
      change f (finiteScales c (p.finite j z.1) (p.scale j) z.2) = _
      exact congrArg f (key_scales hc hz).symm
    rw [← e2]
    exact h1.congr e1
  let δ : ℕ → ℝ := fun N => 1 / ((N : ℝ) + 1)
  have hδ : ∀ N, 0 < δ N := fun N => Nat.one_div_pos_of_nat
  -- samples with a small reading
  let D : ℕ → Set (Ω × MosaicMarks) := fun N => S ∩ ⋃ j, ⋃ _ : N ≤ j, {z | Q j z < δ N}
  have hD : ∀ N, NullMeasurableSet (D N) W := fun N =>
    hst.inter (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => measurableSet_lt (hQ j) measurable_const).nullMeasurableSet
  have hanti : Antitone D := fun N M hNM z ⟨hz0,hz⟩ => by
    obtain ⟨j,hj,h2⟩ := mem_iUnion₂.1 hz
    exact ⟨hz0,mem_iUnion₂.2 ⟨j,hNM.trans hj,(show Q j z < δ M from h2).trans_le (Nat.one_div_le_one_div hNM)⟩⟩
  have hnull : W (⋂ N, D N) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 hω)
    intro hz'
    obtain ⟨η,hη,hj⟩ := hz' (mem_iInter.1 hz 0).1
    obtain ⟨J,hJ⟩ := eventually_atTop.1 hj
    obtain ⟨N,hN⟩ := exists_nat_one_div_lt hη
    obtain ⟨j,hj,h3⟩ := mem_iUnion₂.1 (mem_iInter.1 hz (max N J)).2
    have h5 : δ (max N J) ≤ 1 / ((N : ℝ) + 1) := Nat.one_div_le_one_div (le_max_left _ _)
    exact absurd h3 (not_lt.2 (h5.trans (hN.le.trans (hJ j ((le_max_right _ _).trans hj)))))
  have hDlim : Tendsto (fun N => W (D N)) atTop (𝓝 0) := by
    rw [← hnull]
    exact tendsto_measure_iInter_atTop hD hanti ⟨0,((measure_mono inter_subset_left).trans_lt fS.lt_top).ne⟩
  -- open sets of scales where a small reading is likely from level J on
  let P (N J : ℕ) (U : Set ChartScales) : Prop := IsOpen U ∧ ∀ j ≥ J, ∀ k, ValidKey p c bound j k →
    keyScales c (p.scale j) k ∈ U → 1/2 ≤ givenKey p c bound j k {z | Q j z < δ N}
  let G : ℕ → ℕ → Set ChartScales := fun N J => ⋃₀ {U | P N J U}
  have hG : ∀ N J, IsOpen (G N J) := fun N J => isOpen_sUnion fun U hU => hU.1
  have hGm : ∀ N, Monotone (G N) := fun N a b hab => sUnion_subset_sUnion fun U hU => ⟨hU.1,fun j hj => hU.2 j (hab.trans hj)⟩
  have hGk : ∀ N J, ∀ j ≥ J, ∀ k, ValidKey p c bound j k → keyScales c (p.scale j) k ∈ G N J →
      1/2 ≤ givenKey p c bound j k {z | Q j z < δ N} := by
    rintro N J j hj k h1 ⟨U,hU,h2⟩
    exact hU.2 j hj k h1 h2
  have bound1 : ∀ N J, ν (G N J) ≤ 2 * W (D N) := by
    intro N J
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    have fD : W (D N) ≠ ∞ := ((measure_mono inter_subset_left).trans_lt fS.lt_top).ne
    have f1 : 2 * W (D N) + η ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) fD,ENNReal.coe_ne_top⟩
    have t1 := (ENNReal.Tendsto.const_mul (a := 2) hunst (.inr (by norm_num))).add hatyp
    rw [mul_zero, add_zero] at t1
    have t2 : ∀ᶠ j in atTop, (μ j).real (G N J) ≤ (2 * W (D N) + η).toReal := by
      filter_upwards [t1.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < η from ENNReal.coe_pos.2 hη)), eventually_ge_atTop N,
        eventually_ge_atTop J] with j j1 j2 j3
      refine ENNReal.toReal_mono f1 ?_
      have := hfin j
      let K : Set (RawChartKey c) := {k | (KeyTypical c (p.scale j) k ∧ FairKey p c bound j k) ∧ keyScales c (p.scale j) k ∈ G N J}
      have m1 := mass_keys (μ := finiteChartMeasure p c bound j) (hk j) (S := {z | Q j z < δ N})
        (measurableSet_lt (hQ j) measurable_const) (K := K) fun a ha h0 => hGk N J j j3 a ⟨h0,ha.1⟩ ha.2
      have m2 : finiteChartMeasure p c bound j {z | Q j z < δ N} ≤ W (E j \ S) + W (D N) := by
        rw [finiteChartMeasure, Measure.restrict_apply (measurableSet_lt (hQ j) measurable_const)]
        refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
        by_cases hzS : z ∈ S
        · exact .inr ⟨hzS,mem_iUnion₂.2 ⟨j,j2,hz.1⟩⟩
        · exact .inl ⟨hz.2,hzS⟩
      calc μ j (G N J) = finiteChartMeasure p c bound j {z | keyScales c (p.scale j) (finiteKey p c j z) ∈ G N J} :=
            Measure.map_apply ((hks j).comp (hk j)) (hG N J).measurableSet
        _ ≤ finiteChartMeasure p c bound j (finiteKey p c j ⁻¹' K) +
              finiteChartMeasure p c bound j {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))} := by
            refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
            by_cases ht : KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z)
            · exact .inl ⟨ht,hz⟩
            · exact .inr ht
        _ ≤ 2 * (W (E j \ S) + W (D N)) + finiteChartMeasure p c bound j {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))} := by
            gcongr; exact m1.trans (by gcongr)
        _ = 2 * W (D N) + (2 * W (E j \ S) + finiteChartMeasure p c bound j {z | ¬ (KeyTypical c (p.scale j) (finiteKey p c j z) ∧ FairKey p c bound j (finiteKey p c j z))}) := by
            ring
        _ ≤ _ := by gcongr
    have t3 := mass_open hμ hν hlim (hG N J) t2
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) f1).1 t3
  have bound2 : ν (⋂ N, ⋃ J, G N J) = 0 := by
    refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun N => 2 * W (D N)) ?_ fun N => ?_) zero_le
    · simpa using ENNReal.Tendsto.const_mul (a := 2) hDlim (.inr (by norm_num))
    · exact (measure_mono (iInter_subset _ N)).trans (le_of_tendsto' (tendsto_measure_iUnion_atTop (hGm N)) fun J => bound1 N J)
  refine (measure_eq_zero_iff_ae_notMem.1 bound2).mono fun s hs κ hκ => ?_
  obtain ⟨N,hN⟩ : ∃ N, ∀ J, s ∉ G N J := by simpa using hs
  refine ⟨δ N,hδ N,fun hsure => ?_⟩
  -- keys along s where a small reading is not likely
  obtain ⟨U,hU⟩ := (𝓝 s).exists_antitone_basis
  have pick : ∀ n : ℕ, ∃ᶠ j in atTop, ∃ k, ValidKey p c bound j k ∧ keyScales c (p.scale j) k ∈ U n ∧
      givenKey p c bound j k {z | Q j z < δ N} < 1/2 := by
    intro n
    rw [frequently_atTop]
    intro J
    by_contra hno
    push Not at hno
    refine hN J ⟨interior (U n),⟨isOpen_interior,fun j hj k h1 h2 => hno j hj k h1 (interior_subset h2)⟩,
      mem_interior_iff_mem_nhds.2 (hU.1.mem_of_mem trivial)⟩
  obtain ⟨φ,hφ,hφk⟩ := extraction_forall_of_frequently pick
  choose k k1 k2 k3 using hφk
  let κ' : ℕ → RawChartKey c := fun j => if hj : ∃ n, φ n = j then k hj.choose else κ j
  have hκφ : ∀ n, κ' (φ n) = k n := fun n => by
    have hj : ∃ m, φ m = φ n := ⟨n,rfl⟩
    have e : hj.choose = n := hφ.injective hj.choose_spec
    simp only [κ', dite_eq_left hj]
    rw [e]
  have hκ' : AlongKeys p c bound s κ' := by
    constructor
    · filter_upwards [hκ.1] with j hj
      by_cases hn : ∃ n, φ n = j
      · obtain ⟨n,rfl⟩ := hn
        rw [hκφ]; exact k1 n
      · simp only [κ', dite_eq_right hn]; exact hj
    · rw [hU.1.tendsto_right_iff]
      intro m _
      filter_upwards [hκ.2 (hU.1.mem_of_mem (i := m) trivial), eventually_ge_atTop (φ m)] with j j1 j2
      by_cases hn : ∃ n, φ n = j
      · obtain ⟨n,rfl⟩ := hn
        rw [hκφ]
        exact hU.2 (hφ.le_iff_le.1 j2) (k2 n)
      · simp only [κ', dite_eq_right hn]; exact j1
  have hlast := (hsure κ' hκ').comp hφ.tendsto_atTop
  obtain ⟨n,hn⟩ := (hlast.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1/2 by norm_num))).exists
  dsimp only [Function.comp] at hn
  rw [hκφ] at hn
  have := hfin (φ n)
  have hpr : IsProbabilityMeasure (givenKey p c bound (φ n) (k n)) :=
    ProbabilityTheory.cond_isProbabilityMeasure (k1 n).1
  have hSm : MeasurableSet {z | Q (φ n) z < δ N} := measurableSet_lt (hQ _) measurable_const
  have h7 := measure_add_measure_compl (μ := givenKey p c bound (φ n) (k n)) hSm
  rw [measure_univ] at h7
  have h8 := ENNReal.add_lt_add (k3 n) hn
  rw [ENNReal.add_halves] at h8
  exact h8.ne h7

/-- The three Borel statements are proved. -/
theorem borel : BorelReads := ⟨P967.readout_borel,P967.cut_borel,P551.ChartMarkingFinite_of⟩

end CriticalFK.P2122
