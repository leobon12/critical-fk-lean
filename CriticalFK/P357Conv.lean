import CriticalFK.P357L2

/-! U8.6c, first clause for a test on the whole plane. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (TestC logCov)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P357
open P356

/-- The smoothed test: `smo φ η` pairs with `h` like `φ` with the smoothed field. -/
theorem exists_smo (φ : PlaneTest) {η : ℝ} (hη : 0 < η) : ∃ I : PlaneTest,
    (∫ z, I z = ∫ z, φ z) ∧ ∀ h : PlaneField, h I = ∫ y, φ y * h (bmp η y) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have h0 : ∀ y ∉ Metric.closedBall (0 : ℂ) R, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hR h)
  have hc : Continuous fun y => φ y := φ.contDiff.continuous
  obtain ⟨I, hI, -⟩ := QLE.Eb.pair_cv (U := ⊤) (0 : PlaneField) hc h0 (theta_mol hη) (subset_univ _)
  refine ⟨I, ?_, fun h => ?_⟩
  · rw [← QLE.Eb.integral_cv hc φ.hasCompactSupport (theta_mol hη)]
    exact integral_congr_ae (ae_of_all _ hI)
  · obtain ⟨J, hJ, h2⟩ := QLE.Eb.pair_cv (U := ⊤) h hc h0 (theta_mol hη) (subset_univ _)
    rw [show I = J from TestFunction.ext fun x => (hI x).trans (hJ x).symm]
    exact h2

def smo (φ : PlaneTest) (η : ℝ) : PlaneTest :=
  if hη : 0 < η then (exists_smo φ hη).choose else φ

theorem smo_int (φ : PlaneTest) {η : ℝ} (hη : 0 < η) : ∫ z, smo φ η z = ∫ z, φ z := by
  rw [smo, dite_eq_left hη]; exact (exists_smo φ hη).choose_spec.1

theorem smo_eval (φ : PlaneTest) {η : ℝ} (hη : 0 < η) (h : PlaneField) :
    h (smo φ η) = ∫ y, φ y * h (bmp η y) := by
  rw [smo, dite_eq_left hη]; exact (exists_smo φ hη).choose_spec.2 h

theorem smo_tendsto (φ : PlaneTest) (h : PlaneField) :
    Tendsto (fun η => h (smo φ η)) (𝓝[>] (0 : ℝ)) (𝓝 (h φ)) := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have h0 : ∀ y ∉ Metric.closedBall (0 : ℂ) R, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hR h)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨s, hs, H⟩ := QLE.Eb.sm_lim (U := ⊤) h φ h0 one_pos (subset_univ _) (half_pos hε)
  filter_upwards [Ioc_mem_nhdsGT hs] with η hη
  rw [Real.dist_eq, smo_eval φ hη.1]
  exact (H η (theta η) (theta_mol hη.1) hη.2).trans_lt (half_lt_self hε)

/-- The smoothing error of a test. -/
def gap (φ : PlaneTest) (η : ℝ) : TestC := smo φ η - φ

/-- The variance of the smoothing error. -/
theorem smo_sq (φ : PlaneTest) {η : ℝ} (hη : 0 < η) :
    Integrable (fun h : PlaneField => (h (smo φ η) - h φ) ^ 2) Q ∧
    ∫ h, (h (smo φ η) - h φ) ^ 2 ∂Q = logCov (gap φ η) (gap φ η) ∧
    0 ≤ logCov (gap φ η) (gap φ η) := by
  set p : TestC := gap φ η with hp
  have hp0 : ∫ z, p z = 0 := by
    have : ∫ z, p z = (∫ z, smo φ η z) - ∫ z, φ z :=
      integral_sub ((smo φ η).contDiff.continuous.integrable_of_hasCompactSupport
        (smo φ η).hasCompactSupport)
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    rw [this, smo_int φ hη, sub_self]
  have hv := Lib.N76_1LogCov.logCov_self_nonneg p hp0
  have hl := P40.wholePlane_neutral_law p hp0
  have he : ∀ h : PlaneField, h (smo φ η) - h φ = h p := fun h => (map_sub h _ _).symm
  simp only [he]
  have hm : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 (logCov p p).toNNReal) := memLp_id_gaussianReal 2
  rw [← hl] at hm
  have h1 : MemLp (fun h : PlaneField => h p) 2 Q := hm.comp_of_map (ev_meas p).aemeasurable
  refine ⟨h1.integrable_sq, ?_, hv⟩
  have h2 : Var[id; gaussianReal 0 (logCov p p).toNNReal] = _ := variance_id_gaussianReal
  have h3 : ∫ x, (id x : ℝ) ∂gaussianReal 0 (logCov p p).toNNReal = 0 := integral_id_gaussianReal
  rw [variance_of_integral_eq_zero aemeasurable_id h3, ← hl, Real.coe_toNNReal _ hv] at h2
  rw [← h2]
  exact (integral_map (ev_meas p).aemeasurable (f := fun x : ℝ => (id x) ^ 2)
    (measurable_id.pow_const 2).aestronglyMeasurable).symm

theorem smo_sq_tendsto (φ : PlaneTest) :
    Tendsto (fun η => ∫ h, (h (smo φ η) - h φ) ^ 2 ∂Q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun η => ∫ h : PlaneField, Real.cos (h (smo φ η) - h φ) ∂Q)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : PlaneField, (1 : ℝ) ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun η => ?_) (Eventually.of_forall fun η => ae_of_all _ fun h => ?_)
      (integrable_const _) (ae_of_all _ fun h => ?_)
    · exact (Real.measurable_cos.comp ((ev_meas _).sub (ev_meas _))).aestronglyMeasurable
    · exact Real.abs_cos_le_one _
    · have := (Real.continuous_cos.tendsto 0).comp (tendsto_sub_nhds_zero_iff.2 (smo_tendsto φ h))
      rwa [Real.cos_zero] at this
  rw [integral_const, probReal_univ, one_smul] at h1
  have h2 : Tendsto (fun η => -2 * Real.log (∫ h : PlaneField, Real.cos (h (smo φ η) - h φ) ∂Q))
      (𝓝[>] (0 : ℝ)) (𝓝 (-2 * Real.log 1)) := (h1.log one_ne_zero).const_mul _
  rw [Real.log_one, mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  rw [(smo_sq φ hη).2.1]
  have hp0 : ∫ z, (gap φ η) z = 0 := by
    have : ∫ z, (gap φ η) z = (∫ z, smo φ η z) - ∫ z, φ z :=
      integral_sub ((smo φ η).contDiff.continuous.integrable_of_hasCompactSupport
        (smo φ η).hasCompactSupport)
        (φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
    rw [this, smo_int φ hη, sub_self]
  have h3 := mean_cos (gap φ η) hp0 0
  simp only [add_zero, Real.cos_zero, one_mul] at h3
  have he : ∀ h : PlaneField, h (smo φ η) - h φ = h (gap φ η) := fun h =>
    (map_sub h _ _).symm
  simp only [he]
  rw [h3, Real.log_exp]; ring

/-- The tested reader splits into the smoothed field and the averaged errors. -/
theorem tested_eq (φ : PlaneTest) {η : ℝ} (hη : 0 < η) : ∀ᵐ h ∂Q,
    S16.testedLogBallReader (S01.criticalChaos h) m0 η φ = h (smo φ η) + tst φ η h := by
  have hc : Continuous fun y => φ y := φ.contDiff.continuous
  filter_upwards [(err_int hη hc φ.hasCompactSupport).prod_right_ae] with h hh
  have i2 : Integrable fun y => φ y * h (bmp η y) :=
    (hc.mul (bmp_cont hη h)).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_right
  rw [smo_eval φ hη, tst, ← integral_add i2 hh]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show φ y * S16.logBallReader (S01.criticalChaos h) m0 η y = φ y * h (bmp η y) +
    φ y * (S16.logBallReader (S01.criticalChaos h) m0 η y - h (bmp η y))
  ring

theorem plane_int (φ : PlaneTest) {η : ℝ} (hη : 0 < η) : Integrable (fun h =>
    |S16.testedLogBallReader (S01.criticalChaos h) m0 η φ - h φ| ^ 2) Q := by
  have hc : Continuous fun y => φ y := φ.contDiff.continuous
  have hm : Measurable fun h : PlaneField =>
      |S16.testedLogBallReader (S01.criticalChaos h) m0 η φ - h φ| ^ 2 := by
    have a : Measurable fun h : PlaneField => S01.criticalChaos h := P53.measurable_criticalChaos ⊤
    have b := Measurable.comp (g := fun μ => S16.testedLogBallReader μ m0 η φ)
      (f := fun h : PlaneField => S01.criticalChaos h) (measurable_tested m0 η hc) a
    exact (continuous_abs.measurable.comp (b.sub (ev_meas φ))).pow_const 2
  refine (((smo_sq φ hη).1.const_mul 2).add ((tst_sq_int hη hc φ.hasCompactSupport).const_mul 2)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [tested_eq φ hη] with h hh
  rw [Real.norm_of_nonneg (by positivity), sq_abs, hh]
  show _ ≤ 2 * (h (smo φ η) - h φ) ^ 2 + 2 * tst φ η h ^ 2
  nlinarith [sq_nonneg (h (smo φ η) - h φ - tst φ η h)]

/-- **U8.6c, first clause, on the plane.** -/
theorem plane_tendsto (φ : PlaneTest) : Tendsto (fun η => ∫ h,
    |S16.testedLogBallReader (S01.criticalChaos h) m0 η φ - h φ| ^ 2 ∂Q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : Continuous fun y => φ y := φ.contDiff.continuous
  have h1 := ((smo_sq_tendsto φ).const_mul 2).add ((tst_tendsto hc φ.hasCompactSupport).const_mul 2)
  rw [mul_zero, add_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun η => integral_nonneg fun h => by positivity) ?_ h1
  filter_upwards [self_mem_nhdsWithin] with η hη
  have i1 := (smo_sq φ hη).1.const_mul 2
  have i2 := (tst_sq_int hη hc φ.hasCompactSupport).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  refine integral_mono_ae (plane_int φ hη) (i1.add i2) ?_
  filter_upwards [tested_eq φ hη] with h hh
  show |_| ^ 2 ≤ 2 * (h (smo φ η) - h φ) ^ 2 + 2 * tst φ η h ^ 2
  rw [sq_abs, hh]
  nlinarith [sq_nonneg (h (smo φ η) - h φ - tst φ η h)]

end CriticalFK.P357
