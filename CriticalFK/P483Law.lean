import CriticalFK.P158Law
import CriticalFK.P81
import CriticalFK.P483Step
import CriticalFK.P82Scaling
import CriticalFK.S48DefsLimit
import CriticalFK.S48DefsFinite
import CriticalFK.P166Infinite

/-! P483: the areas of the finite disks converge in law to the area of the critical disk of length 1, and a
sequence with this limit law whose lower limit is at least the limit converges in probability. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal BigOperators Classical
namespace CriticalFK.P483

theorem volume_limit : S03.E3_7 := P81.E3_7_of (P81.U3_densityLimit_of disk_bounds endpoint) disk_bounds

instance tape_probability : IsProbabilityMeasure S48.tapeLaw := by unfold S48.tapeLaw; infer_instance

lemma measurable_finiteArea : Measurable S48.finiteArea :=
  (Measurable.of_discrete (f := fun D : S08.Filling => S03.diskVolume D.2 * S48.areaUnit D.1)).comp measurable_fst

lemma finite_law_area (k : ℕ) : (S48.finiteLaw k).map S48.finiteArea = S03.scaledVolumeLaw k (S48.areaUnit k) := by
  have := volume_limit.1 k
  have hs : Measurable (Sigma.mk k : S03.Disk k → S08.Filling) := .of_discrete
  have : IsProbabilityMeasure ((S03.criticalDisk k).map (Sigma.mk k : S03.Disk k → S08.Filling)) := inferInstance
  have e : S48.finiteArea = (fun D : S08.Filling => S03.diskVolume D.2 * S48.areaUnit D.1) ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map .of_discrete measurable_fst, S48.finiteLaw]
  change Measure.map _ (Measure.fst _) = _
  rw [Measure.fst_prod, Measure.map_map .of_discrete hs, S03.scaledVolumeLaw]
  congr 1; funext D; simp [mul_comm]

/-- The law of the area of the limit disk. -/
theorem limit_law_area : S48.unitLaw.map S48.LoopDisk.totalArea = S03.inverseExponentialLaw 1 := by
  have hp : IsProbabilityMeasure (S05.K 2 1) := P101.K_prob P158.l44 (Or.inr rfl) one_pos
  have e : S48.LoopDisk.totalArea = P158.ar ∘ Prod.fst := rfl
  rw [e, ← Measure.map_map P158.meas_ar measurable_fst, S48.unitLaw]
  change Measure.map _ (Measure.fst _) = _
  rw [Measure.fst_prod, P158.K_ar one_pos, P81.exponential_map one_pos]

lemma measurable_totalArea : Measurable S48.LoopDisk.totalArea := P158.meas_ar.comp measurable_fst

theorem area_limit (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun k => ∫ x, f (S48.finiteArea x) ∂S48.finiteLaw k) atTop
      (𝓝 (∫ y, f (S48.LoopDisk.totalArea y) ∂S48.unitLaw)) := by
  have hc : Continuous fun y : ℝ => y * (8 * (1 : ℝ) ^ 2 / Real.pi ^ 2) := by fun_prop
  have h1 := volume_limit.2.2.2.2.2 (f.compContinuous ⟨_, hc⟩)
  have h2 : ∫ y, f (S48.LoopDisk.totalArea y) ∂S48.unitLaw =
      ∫ y, f (y * (8 * (1 : ℝ) ^ 2 / Real.pi ^ 2)) ∂S03.inverseExponentialLaw (Real.pi / √8) := by
    rw [← integral_map (μ := S48.unitLaw) measurable_totalArea.aemeasurable f.continuous.aestronglyMeasurable,
      limit_law_area, ← P82.limit_law volume_limit one_pos,
      integral_map hc.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  rw [h2]
  refine h1.congr fun k => ?_
  rw [← integral_map (μ := S48.finiteLaw k) measurable_finiteArea.aemeasurable f.continuous.aestronglyMeasurable,
    finite_law_area]
  unfold S03.scaledVolumeLaw
  rw [integral_map (Measurable.of_discrete).aemeasurable f.continuous.aestronglyMeasurable,
    integral_map (Measurable.of_discrete).aemeasurable (BoundedContinuousFunction.continuous _).aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun D => ?_)
  simp only [BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk, S48.areaUnit]
  congr 1; ring

/-- A bounded increasing function. -/
def squash : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup Real.arctan Real.continuous_arctan (Real.pi / 2) fun x => by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

lemma squash_apply (x : ℝ) : squash x = Real.arctan x := rfl

/-- **Lower limit at least `A` and limit law that of `A` give convergence along a subsequence.** -/
theorem subsequence {Z : Type*} [MeasurableSpace Z] {Q : Measure Z} [IsProbabilityMeasure Q] {X : ℕ → Z → ℝ} {A : Z → ℝ}
    (hX : ∀ n, Measurable (X n)) (hA : Measurable A)
    (hlaw : Tendsto (fun n => ∫ z, squash (X n z) ∂Q) atTop (𝓝 (∫ z, squash (A z) ∂Q)))
    (hlow : ∀ᵐ z ∂Q, ∀ ε > 0, ∀ᶠ n in atTop, A z - ε ≤ X n z) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ z ∂Q, Tendsto (fun n => X (s n) z) atTop (𝓝 (A z)) := by
  have mX : ∀ n, Measurable fun z => squash (X n z) := fun n => squash.continuous.measurable.comp (hX n)
  have mA : Measurable fun z => squash (A z) := squash.continuous.measurable.comp hA
  have bd : ∀ x, ‖squash x‖ ≤ ‖squash‖ := squash.norm_coe_le_norm
  have iX : ∀ n, Integrable (fun z => squash (X n z)) Q := fun n =>
    .of_bound (mX n).aestronglyMeasurable ‖squash‖ (.of_forall fun _ => bd _)
  have iA : Integrable (fun z => squash (A z)) Q := .of_bound mA.aestronglyMeasurable ‖squash‖ (.of_forall fun _ => bd _)
  have mp : ∀ n, Measurable fun z => max (squash (A z) - squash (X n z)) 0 := fun n =>
    (mA.sub (mX n)).max measurable_const
  -- the positive part
  have h1 : Tendsto (fun n => ∫ z, max (squash (A z) - squash (X n z)) 0 ∂Q) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := Q) (fun _ => ‖squash‖ + ‖squash‖)
      (f := fun _ => (0 : ℝ)) (F := fun n z => max (squash (A z) - squash (X n z)) 0)
      (fun n => (mp n).aestronglyMeasurable) (integrable_const _) (fun n => .of_forall fun z => ?_) ?_
    · simpa using this
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ((le_abs_self _).trans ((norm_sub_le _ _).trans (add_le_add (bd _) (bd _)))) (by positivity)
    · filter_upwards [hlow] with z hz
      refine Metric.tendsto_atTop'.2 fun ε hε => ?_
      have hcont := Metric.continuousAt_iff.1 (squash.continuous.continuousAt (x := A z)) ε hε
      obtain ⟨δ, hδ, hd⟩ := hcont
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hz (δ / 2) (by positivity))
      refine ⟨N, fun n hn => ?_⟩
      have h2 : squash (A z - δ / 2) ≤ squash (X n z) := Real.arctan_strictMono.monotone (hN n hn.le)
      have h3 := hd (x := A z - δ / 2) (by rw [Real.dist_eq]; rw [abs_lt]; constructor <;> linarith)
      rw [Real.dist_eq, abs_lt] at h3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)]
      exact max_lt (by linarith [h3.1]) hε
  have h2 : Tendsto (fun n => ∫ z, |squash (X n z) - squash (A z)| ∂Q) atTop (𝓝 0) := by
    have e : ∀ n, ∫ z, |squash (X n z) - squash (A z)| ∂Q =
        2 * (∫ z, max (squash (A z) - squash (X n z)) 0 ∂Q) + ((∫ z, squash (X n z) ∂Q) - ∫ z, squash (A z) ∂Q) := by
      intro n
      have ip : Integrable (fun z => max (squash (A z) - squash (X n z)) 0) Q := (iA.sub (iX n)).pos_part
      have iS : Integrable (fun z => squash (X n z) - squash (A z)) Q := (iX n).sub iA
      rw [← integral_const_mul, ← integral_sub (iX n) iA, ← integral_add (ip.const_mul 2) iS]
      refine integral_congr_ae (.of_forall fun z => ?_)
      simp only
      rcases le_total (squash (A z)) (squash (X n z)) with h | h
      · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
    simp_rw [e]
    simpa using (h1.const_mul 2).add (hlaw.sub_const (∫ z, squash (A z) ∂Q))
  have h3 : Tendsto (fun n => ∫⁻ z, ENNReal.ofReal |squash (X n z) - squash (A z)| ∂Q) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal h2
    rw [ENNReal.ofReal_zero] at this
    refine this.congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal ((iX n).sub iA).abs (.of_forall fun z => abs_nonneg _)
  obtain ⟨s, hs, hae⟩ := P166.exists_ae_subseq
    (fun n => ((mX n).sub mA).abs.ennreal_ofReal) h3
  refine ⟨s, hs, hae.mono fun z hz => ?_⟩
  have h4 : Tendsto (fun n => |squash (X (s n) z) - squash (A z)|) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hz
    simpa [Function.comp_def, ENNReal.toReal_ofReal] using this
  have h5 : Tendsto (fun n => Real.arctan (X (s n) z)) atTop (𝓝 (Real.arctan (A z))) :=
    tendsto_iff_dist_tendsto_zero.2 h4
  have h6 := (Real.continuousAt_tan.2 (Real.cos_arctan_pos (A z)).ne').tendsto.comp h5
  simpa [Function.comp_def, Real.tan_arctan] using h6

end CriticalFK.P483
