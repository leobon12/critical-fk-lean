import CriticalFK.P605Radial
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-! The bad radial/height event vanishes under its explicit finite measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P605
open S49

theorem collar_le : ringWin (Real.exp (-1)) ≤ pWin := by
  have hs : ring (Real.exp (-1)) ⊆ ring 0 := fun _ hu =>
    ⟨(Real.exp_pos _).trans hu.1, hu.2⟩
  intro z hz
  exact interior_mono hs hz

theorem measurable_collar : Measurable collar :=
  Lib.N2_3R.measurable_restrictField collar_le

instance : IsProbabilityMeasure radLaw := by unfold radLaw; infer_instance
instance : IsProbabilityMeasure collarLaw :=
  (Measure.isProbabilityMeasure_map_iff measurable_collar.aemeasurable).2 inferInstance
instance (m : ℝ) : IsFiniteMeasure (radHeight m) := by
  unfold radHeight
  infer_instance

theorem measurableSet_good (b : Collar → ℝ) (hb : Measurable b) (l R : ℝ) :
    MeasurableSet {p : (Rad × ℝ) × Collar | good b l R p.1 p.2} := by
  have he : Measurable (fun p : (Rad × ℝ) × Collar => edge b l p.2) :=
    measurable_const.sub (hb.comp measurable_snd)
  have hT := measurable_lastTime.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.sub he))
  exact (measurableSet_lt he measurable_fst.snd).inter
    (measurableSet_lt measurable_const hT)

theorem eventually_good (b : Collar → ℝ) (R : ℝ) (a : Rad × ℝ) (c : Collar)
    (ha : Tendsto (lastTime a.1) atTop atTop) :
    ∀ᶠ l in 𝓝[>] (0 : ℝ), good b l R a c := by
  have hM : Tendsto (fun l => a.2 - edge b l c) (𝓝[>] (0 : ℝ)) atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually_le_atBot (a.2 + b c - B)]
      with l hl
    dsimp [edge]
    linarith
  filter_upwards [hM.eventually_gt_atTop 0, (ha.comp hM).eventually_gt_atTop R]
    with l hl hT
  exact ⟨by linarith, hT⟩

theorem badMass_tendsto (b : Collar → ℝ) (hb : Measurable b) (m R : ℝ) :
    Tendsto (fun l => badMass m l R b) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μ := (radHeight m).prod collarLaw
  let f : ℝ → (Rad × ℝ) × Collar → ℝ≥0∞ :=
    fun l p => if good b l R p.1 p.2 then 0 else 1
  have hf (l : ℝ) : Measurable (f l) :=
    measurable_const.ite (measurableSet_good b hb l R) measurable_const
  have ha : ∀ᵐ p ∂μ, Tendsto (lastTime p.1.1) atTop atTop :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae ae_lastTime_tendsto)
  have h := tendsto_lintegral_filter_of_dominated_convergence
    (μ := μ) (l := 𝓝[>] (0 : ℝ)) (F := f) (f := fun _ => 0) (fun _ => 1)
    (Eventually.of_forall hf)
    (Eventually.of_forall fun l => Eventually.of_forall fun p => by
      dsimp [f]; split_ifs <;> simp)
    (by simp [μ]) (ha.mono fun p hp => ?_)
  · have he (l : ℝ) : (∫⁻ p, f l p ∂μ) = badMass m l R b :=
      lintegral_prod _ (hf l).aemeasurable
    simpa only [lintegral_zero, he] using h
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_good b R p.1 p.2 hp] with l hl
    simp [f, hl]

theorem badMass_small (b : Collar → ℝ) (hb : Measurable b) (m R η : ℝ)
    (hη : 0 < η) :
    ∃ l₀ > (0 : ℝ), ∀ l ∈ Ioo 0 l₀, badMass m l R b ≤ ENNReal.ofReal η := by
  have h := (ENNReal.tendsto_nhds_zero.1 (badMass_tendsto b hb m R))
    (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  obtain ⟨l₀, hl₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨l₀, hl₀, fun l hl => hsub hl⟩

end CriticalFK.P605
