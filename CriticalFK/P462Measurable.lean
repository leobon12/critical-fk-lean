import CriticalFK.P462Path
import CriticalFK.P462Inverse
import MoT.SrfChain

/-! P462, 11: all coordinates of `tourOf` are measurable (`Q13_measurable`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P462
open S44

variable {Ω : Type} [MeasurableSpace Ω] {H : Ω → HField} {θ : Ω → ℝ≥0 → ℝ≥0} {W : Ω → ℝ≥0 → ℝ}

/-- Good samples with their measurable capacity data. -/
structure Rc (H : Ω → HField) (θ : Ω → ℝ≥0 → ℝ≥0) (W : Ω → ℝ≥0 → ℝ) : Prop where
  rd : Rd H
  cap : ∀ ω, IsCapacity (H ω) (θ ω) (W ω)
  time : ∀ t, Measurable fun ω => θ ω t
  drive : ∀ t, Measurable fun ω => W ω t

theorem Rc.tc (R : Rc H θ W) (ω : Ω) : Tc (θ ω) := IsCapacity.tc (R.cap ω)

theorem Rc.start (R : Rc H θ W) (n : ℕ) : Measurable fun ω => tourStart (H ω) (θ ω) n := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun ω => tourStart (H ω) (θ ω) n) ⁻¹' Iic t = {ω | slowBefore (H ω) (contact (H ω) n) ≤ (θ ω t : ℝ)} := by
    ext ω; exact (R.tc ω).start_le
  rw [e]
  exact measurableSet_le (R.rd.before (R.rd.contact n)) (measurable_coe_nnreal_real.comp (R.time t))

theorem Rc.stop (R : Rc H θ W) (n : ℕ) : Measurable fun ω => tourEnd (H ω) (θ ω) n := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun ω => tourEnd (H ω) (θ ω) n) ⁻¹' Iic t = {ω | slowAfter (H ω) (contact (H ω) n) ≤ (θ ω t : ℝ)} := by
    ext ω; exact (R.tc ω).back_le
  rw [e]
  exact measurableSet_le (R.rd.after (R.rd.contact n)) (measurable_coe_nnreal_real.comp (R.time t))

theorem Rc.inside (R : Rc H θ W) (n : ℕ) (t : ℝ≥0) :
    MeasurableSet {ω | t ∈ Ioo (tourStart (H ω) (θ ω) n) (tourEnd (H ω) (θ ω) n)} := by
  have h1 : MeasurableSet {ω | tourStart (H ω) (θ ω) n < t} := measurableSet_lt (R.start n) measurable_const
  have h2 : MeasurableSet {ω | t < tourEnd (H ω) (θ ω) n} := measurableSet_lt measurable_const (R.stop n)
  exact h1.inter h2

theorem Rc.force (R : Rc H θ W) (t : ℝ≥0) : Measurable fun ω => (tourOf (H ω) (θ ω) (W ω)).force t := by
  refine meas_cases (E := fun n => {ω | Met (H ω) n} ∩ {ω | t ∈ Ioo (tourStart (H ω) (θ ω) n) (tourEnd (H ω) (θ ω) n)})
    (F := fun n ω => W ω t - turn (H ω) n *
      Real.sqrt (min ((t : ℝ) - tourStart (H ω) (θ ω) n) (tourEnd (H ω) (θ ω) n - t)))
    (g := fun ω => W ω t) (fun n => (R.rd.met n).inter (R.inside n t)) (fun n => ?_) (R.drive t) (fun n ω hn => ?_)
    fun ω hn => ?_
  · have h1 := measurable_coe_nnreal_real.comp (R.start n)
    have h2 := measurable_coe_nnreal_real.comp (R.stop n)
    exact (R.drive t).sub ((R.rd.turn n).mul ((measurable_const.sub h1).min (h2.sub measurable_const)).sqrt)
  · exact (R.tc ω).force_in (R.rd.ok ω) hn.1 (Ioo_subset_Icc_self hn.2)
  · exact force_out fun ⟨n, h1, h2⟩ => hn n ⟨h1, h2⟩

theorem Rc.complete (R : Rc H θ W) (u : ℝ≥0) : Measurable fun ω => (tourOf (H ω) (θ ω) (W ω)).complete u := by
  refine measurable_of_Iio fun s => ?_
  have e : (fun ω => (tourOf (H ω) (θ ω) (W ω)).complete u) ⁻¹' Iio s =
      ⋃ i : ℕ, {ω | dt i < s ∧ u < slowTrunk (H ω) (θ ω (dt i))} := by
    ext ω
    have hc : Continuous fun t => slowTrunk (H ω) (θ ω t) := (R.rd.ok ω).tc.comp (R.tc ω).cont
    have hne : {t | u < slowTrunk (H ω) (θ ω t)}.Nonempty :=
      (((st_tendsto (H ω)).comp (R.tc ω).top).eventually_gt_atTop u).exists
    simp only [mem_iUnion, mem_ofPred_eq]
    show sInf {t | u < slowTrunk (H ω) (θ ω t)} < s ↔ _
    constructor
    · intro k
      obtain ⟨t, h1, h2⟩ := exists_lt_of_csInf_lt hne k
      obtain ⟨v, hv, i, rfl⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty _
        (isOpen_Iio.inter (isOpen_lt continuous_const hc)) ⟨t, h2, h1⟩
      exact ⟨i, hv.1, hv.2⟩
    · rintro ⟨i, h1, h2⟩
      exact (show sInf {t | u < slowTrunk (H ω) (θ ω t)} ≤ dt i from csInf_le (OrderBot.bddBelow _) h2).trans_lt h1
  rw [e]
  refine MeasurableSet.iUnion fun i => ?_
  have h2 : MeasurableSet {ω | u < slowTrunk (H ω) (θ ω (dt i))} := measurableSet_lt measurable_const (R.rd.st (R.time _))
  exact (MeasurableSet.const (dt i < s)).inter h2

theorem Rc.excursion (R : Rc H θ W) (j : ℕ) : Measurable fun ω => (tourOf (H ω) (θ ω) (W ω)).excursion j := by
  refine meas_cases (E := fun n => {ω | Names (H ω) (θ ω) j n})
    (F := fun n ω => some (tourStart (H ω) (θ ω) n, tourEnd (H ω) (θ ω) n)) (g := fun _ => none) (fun n => ?_)
    (fun n => MoT.measurable_some.comp ((R.start n).prodMk (R.stop n))) measurable_const (fun n ω hn => ?_) fun ω hn => ?_
  · have h : MeasurableSet (⋂ i : ℕ, {ω | i < j → S05.rationalTime i ∉ Ioo (tourStart (H ω) (θ ω) n) (tourEnd (H ω) (θ ω) n)}) := by
      refine MeasurableSet.iInter fun i => ?_
      by_cases hi : i < j
      · simp only [hi, true_imp_iff]; exact (R.inside n _).compl
      · simp only [hi, false_imp_iff]; exact MeasurableSet.univ
    refine (congrArg MeasurableSet ?_).mp ((R.rd.met n).inter ((R.inside n (S05.rationalTime j)).inter h))
    ext ω
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Names]
  · exact ((R.tc ω).exc_iff (R.rd.ok ω)).2 ⟨n, hn, rfl, rfl⟩
  · exact dite_eq_right fun ⟨n, k⟩ => hn n k

/-- **The exploration is measurable** on a space of good samples. -/
theorem Rc.tour (R : Rc H θ W) : Measurable fun ω => tourOf (H ω) (θ ω) (W ω) := by
  have hs : ∀ ω, Steady (tourOf (H ω) (θ ω) (W ω)) := fun ω => (isTour_of (R.rd.ok ω) (R.cap ω)).2
  have f1 : (fun ω => decide (Continuous (tourOf (H ω) (θ ω) (W ω)).full)) = fun _ => true := by
    funext ω; exact decide_eq_true (hs ω).1
  have f2 : (fun ω => decide (Continuous (tourOf (H ω) (θ ω) (W ω)).trunk)) = fun _ => true := by
    funext ω; exact decide_eq_true (hs ω).2.1
  have f3 : (fun ω => decide (Continuous (tourOf (H ω) (θ ω) (W ω)).driver)) = fun _ => true := by
    funext ω; exact decide_eq_true (hs ω).2.2.1
  have f4 : (fun ω => decide (Continuous (tourOf (H ω) (θ ω) (W ω)).force)) = fun _ => true := by
    funext ω; exact decide_eq_true (hs ω).2.2.2
  refine measurable_comap_iff.2 ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.rd.slow (R.time t)) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.rd.trunk t) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.drive t) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.force t) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.rd.st (R.time t)) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.complete t) ?_
  refine Measurable.prodMk (measurable_pi_iff.2 fun t => R.excursion t) ?_
  refine Measurable.prodMk (f1 ▸ measurable_const) ?_
  refine Measurable.prodMk (f2 ▸ measurable_const) ?_
  exact Measurable.prodMk (f3 ▸ measurable_const) (f4 ▸ measurable_const)

/-- The capacity data of a field, chosen; unique for good samples. -/
def data (h : HField) : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ) :=
  if K : ∃ x : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ), IsCapacity h x.1 x.2 then K.choose else (id, fun _ => 0)

theorem data_spec {h : HField} (K : ∃ θ W, IsCapacity h θ W) : IsCapacity h (data h).1 (data h).2 := by
  have K' : ∃ x : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ), IsCapacity h x.1 x.2 := by
    obtain ⟨θ, W, k⟩ := K; exact ⟨(θ, W), k⟩
  unfold data
  rw [dite_eq_left K']
  exact K'.choose_spec

/-- **Q13, measurability.** -/
theorem Q13_measurable_of (h1 : S44.Q13_trunk) (h2 : S44.Q13_loops) (h3 : S44.Q13_meet) (h4 : S44.Q13_slow)
    (h5 : S44.Q13_driver) : S44.Q13_measurable := by
  have hg : ∀ᵐ h ∂zeroLaw, (Ok h ∧ ∃ θ W, IsCapacity h θ W) ∧
      ∀ n, S10.CellIndex dWin (loopLayer h) n → ∀ u, trunkAt h u ∉ filling h n :=
    ((ae_ok h1 h2 h4).and h5).and (h3.mono fun _ k => k.1)
  obtain ⟨S, hS, hSm, hSg⟩ := hg.exists_measurable_mem
  refine ⟨fun h => (data h).1, fun h => (data h).2, hg.mono fun h k => data_spec k.1.2, ?_⟩
  have rd : Rd (fun ω : S => (ω : HField)) := by
    refine ⟨fun ω => (hSg ω ω.2).1.1, fun ω => (hSg ω ω.2).2, fun u => ?_, h2.1.comp measurable_subtype_coe⟩
    exact ((measurable_pi_apply u).comp h1.2.1).comp measurable_subtype_coe
  have hc : ∀ ω : S, IsCapacity (ω : HField) (data ω).1 (data ω).2 := fun ω => data_spec (hSg ω ω.2).1.2
  have hm := measurable_cap (p := fun ω : S => slow (ω : HField)) (θ := fun ω => (data ω).1) (W := fun ω => (data ω).2)
    (fun t => rd.slow measurable_const) (fun ω => (rd.ok ω).im) (fun ω => (rd.ok ω).far) fun ω => cap_iff.1 (hc ω)
  have R : Rc (fun ω : S => (ω : HField)) (fun ω => (data ω).1) fun ω => (data ω).2 := ⟨rd, hc, hm.1, hm.2⟩
  have h := aemeasurable_restrict_of_measurable_subtype (μ := zeroLaw)
    (f := fun h : HField => tourOf h (data h).1 (data h).2) hSm R.tour
  rwa [Measure.restrict_eq_self_of_ae_mem hS] at h

end CriticalFK.P462
