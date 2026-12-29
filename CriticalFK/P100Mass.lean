import CriticalFK.S05Statements2
import MoT.S04J0

/-! The reference projection of `U4_4_saturation` has infinite mass at `t = 0`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05

theorem index_one_lt {γ : ℝ} (h : Subcritical γ) : 1 < index γ := by
  obtain ⟨h0, _, h2⟩ := h
  have : γ ^ 2 < 4 := by nlinarith
  rw [index, kappa, lt_div_iff₀ (by positivity)]
  linarith

theorem diskConstant_pos (γ : ℝ) : 0 < diskConstant γ := by
  unfold diskConstant
  split_ifs with h
  · exact h.choose_spec.1
  · exact one_pos

def splitDens (γ : ℝ) (z : Split) : ℝ≥0∞ :=
  positiveSplits.indicator (fun z => ENNReal.ofReal (diskConstant γ * total z ^ (-1 - index γ))) z

theorem measurableSet_positive : MeasurableSet positiveSplits :=
  (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem measurable_splitDens (γ : ℝ) : Measurable (splitDens γ) := by
  refine Measurable.indicator ?_ measurableSet_positive
  exact ((((measurable_fst.add measurable_snd).pow_const _).const_mul _)).ennreal_ofReal

theorem splitDens_half (γ : ℝ) (z : Split) :
    splitDens γ ((1 / 2 : ℝ) • z) = ENNReal.ofReal ((1 / 2 : ℝ) ^ (-1 - index γ)) * splitDens γ z := by
  have hm : (1 / 2 : ℝ) • z ∈ positiveSplits ↔ z ∈ positiveSplits := by
    simp [positiveSplits]
  by_cases h : z ∈ positiveSplits
  · unfold splitDens
    rw [indicator_of_mem (hm.2 h), indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
    have e : total ((1 / 2 : ℝ) • z) = 1 / 2 * total z := by simp [total]; ring
    rw [e, Real.mul_rpow (by norm_num) (show 0 ≤ total z from (add_pos h.1 h.2).le)]
    congr 1; ring
  · unfold splitDens
    rw [indicator_of_notMem (mt hm.1 h), indicator_of_notMem h, mul_zero]

theorem splitDens_infinite {γ : ℝ} (h : Subcritical γ) : ∫⁻ z, splitDens γ z = ⊤ := by
  have h1 := index_one_lt h
  have h0 : ∫⁻ z, splitDens γ z ≠ 0 := by
    intro h0
    rw [lintegral_eq_zero_iff (measurable_splitDens γ)] at h0
    have hv : volume positiveSplits = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h0)
      simp only [Pi.zero_apply, mem_ofPred_eq]
      unfold splitDens
      rw [indicator_of_mem hz]
      exact (ENNReal.ofReal_pos.2 (mul_pos (diskConstant_pos γ)
        (Real.rpow_pos_of_pos (add_pos hz.1 hz.2) _))).ne'
    have ho : IsOpen positiveSplits :=
      (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
    exact (ho.measure_pos volume ⟨(1, 1), by simp [positiveSplits]⟩).ne' hv
  by_contra ht
  have hs : ∫⁻ z, splitDens γ ((1 / 2 : ℝ) • z) =
      ENNReal.ofReal |(((1 / 2 : ℝ)) ^ Module.finrank ℝ Split)⁻¹| * ∫⁻ z, splitDens γ z := by
    rw [← lintegral_map (measurable_splitDens γ) (measurable_const_smul (1 / 2 : ℝ)),
      Measure.map_addHaar_smul volume (by norm_num : (1 / 2 : ℝ) ≠ 0), lintegral_smul_measure,
      smul_eq_mul]
  simp_rw [splitDens_half] at hs
  rw [lintegral_const_mul _ (measurable_splitDens γ)] at hs
  have hc := (ENNReal.mul_left_inj h0 ht).1 hs
  have hr : Module.finrank ℝ Split = 2 := by simp [Split]
  rw [hr] at hc
  have hc' := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 hc
  have e4 : |(((1 / 2 : ℝ)) ^ 2)⁻¹| = (1 / 2 : ℝ) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  rw [e4] at hc'
  have := (Real.rpow_lt_rpow_left_iff_of_base_lt_one (x := (1 / 2 : ℝ)) (y := -2) (z := -1 - index γ)
    (by norm_num) (by norm_num)).2 (by linarith)
  exact absurd hc' (ne_of_gt this)

instance stableJumps_prob (γ : ℝ) : IsProbabilityMeasure (stableJumpsLaw γ) := by
  unfold stableJumpsLaw; infer_instance

theorem stableLaw_mass (γ : ℝ) : stableLaw γ univ = 1 := by
  unfold stableLaw
  by_cases h : AEMeasurable (stablePair γ) ((stableJumpsLaw γ).prod (stableJumpsLaw γ))
  · rw [Measure.map_apply_of_aemeasurable h MeasurableSet.univ]; simp
  · rw [Measure.map_of_not_aemeasurable_of_ne_zero h (IsProbabilityMeasure.ne_zero _)]; simp

theorem measurable_eval (t : ℝ≥0) : Measurable fun w : LengthPath => w.val t :=
  (measurable_pi_apply t).comp measurable_subtype_coe

theorem reference_infinite {γ : ℝ} (h : Subcritical γ) : referenceProjection γ 0 univ = ⊤ := by
  have : IsProbabilityMeasure (stableLaw γ) := ⟨stableLaw_mass γ⟩
  have mF : Measurable fun p : Split × LengthPath => (p.1, stoppedPath p.2 0) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun s => (measurable_eval _).comp measurable_snd)
  have eq : (fun p : Split × LengthPath => if positiveThrough p.1 0 p.2 then
      ENNReal.ofReal (diskConstant γ * total (p.1 + p.2.val 0) ^ (-1 - index γ)) else 0) =
      fun p => splitDens γ (p.1 + p.2.val 0) := by
    funext p
    have : positiveThrough p.1 0 p.2 ↔ p.1 + p.2.val 0 ∈ positiveSplits := by
      simp [positiveThrough]
    simp only [this]
    rfl
  unfold referenceProjection
  rw [Measure.map_apply mF MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have mD : Measurable fun p : Split × LengthPath => splitDens γ (p.1 + p.2.val 0) :=
    (measurable_splitDens γ).comp (measurable_fst.add ((measurable_eval 0).comp measurable_snd))
  refine (congrArg (fun f => lintegral _ f) eq).trans ?_
  rw [lintegral_prod_symm _ mD.aemeasurable]
  simp_rw [lintegral_add_right_eq_self (splitDens γ), splitDens_infinite h]
  simp

theorem poissonCuts_mass (γ : ℝ) (t : ℝ≥0) : poissonCuts γ t univ ≤ 1 := by
  unfold poissonCuts
  dsimp only
  split_ifs with h
  · rw [Measure.map_apply MoT.S04J0.measurable_pointMeasure MeasurableSet.univ]
    exact prob_le_one
  · simp

end CriticalFK.P100
