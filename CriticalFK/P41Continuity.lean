import CriticalFK.P41Harmonic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma rho_drift_mono {δ a R s : ℝ} (hδ : 0 ≤ δ) (hs : a ≤ s) (w : MoT.HalfPath) :
    brownRho 0 a R w s ≤ brownRho δ a R w s := by
  simp only [brownRho, zero_mul, add_zero]
  nlinarith [mul_nonneg hδ (sub_nonneg.mpr hs)]

lemma good_drift_mono {δ a T R : ℝ} (hδ : 0 ≤ δ) :
    brownGood 0 a T R ⊆ brownGood δ a T R :=
  fun w hw s hs => (hw s hs).trans (rho_drift_mono hδ hs.1 w)

lemma brownQ_eq_zero {δ a T R : ℝ} (ha : 0 < a) (hT : a ≤ T) (hR : R ≤ 0) :
    brownQ δ a T R = 0 := by
  rw [brownQ, ← integral_indicator (measurableSet_good δ a T R)]
  apply integral_eq_zero_of_ae
  filter_upwards [MoT.S04L1.ae_wiener_zero] with w hw
  apply indicator_of_notMem
  intro h
  have h0 := h a ⟨le_rfl, hT⟩
  have hb : 0 < barrier a := Real.rpow_pos_of_pos ha _
  simp only [brownRho, sub_self, mul_zero, add_zero, Real.toNNReal_zero, hw, sub_zero] at h0
  linarith

lemma brownQ_nonneg {δ a T R : ℝ} (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hT : a ≤ T) :
    0 ≤ brownQ δ a T R := by
  apply setIntegral_nonneg (measurableSet_good δ a T R)
  intro w hw
  exact (weight_bounds hδ ((Real.rpow_nonneg (ha.trans hT) _).trans (hw T ⟨hT, le_rfl⟩))).1

lemma brownQ_le {δ a T R : ℝ} (hδ : δ ∈ Icc (0 : ℝ) 1) (ha : 0 < a)
    (hT : a ≤ T) (hR : 0 ≤ R) : brownQ δ a T R ≤ 2 * R := by
  rcases hR.eq_or_lt with rfl | hR
  · simp [brownQ_eq_zero ha hT le_rfl]
  · have hmono : brownQ δ a T R ≤
        ∫ w in brownAlive δ a T R, weight δ (brownRho δ a R w T) ∂brownLaw := by
      apply setIntegral_mono_set (integrable_weight_rho δ a R T).restrict
      · filter_upwards [ae_restrict_mem (measurableSet_alive δ a T R)] with w hw
        exact (weight_bounds hδ.1 (hw T ⟨hT, le_rfl⟩).le).1
      · exact Eventually.of_forall (good_subset_alive ha)
    rw [B1_Harmonic_of δ hδ a ha.le T hT R hR] at hmono
    exact hmono.trans (weight_bounds hδ.1 hR.le).2

lemma tendsto_weight_rho {a T R : ℝ} (hT : a ≤ T) (w : MoT.HalfPath)
    (hR : 0 ≤ brownRho 0 a R w T) :
    Tendsto (fun δ => weight δ (brownRho δ a R w T))
      (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 (2 * brownRho 0 a R w T)) := by
  have hc : Continuous (fun δ : ℝ => brownRho δ a R w T) := by unfold brownRho; fun_prop
  have hlo : Continuous (fun δ : ℝ => 2 * brownRho δ a R w T *
      Real.exp (-2 * δ * brownRho δ a R w T)) := by fun_prop
  have hhi : Continuous (fun δ : ℝ => 2 * brownRho δ a R w T) := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hlo.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1)))
    ((hhi.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    simpa only [neg_mul] using weight_lower hδ.1 (hR.trans (rho_drift_mono hδ.1 hT w))
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (weight_bounds hδ.1 (hR.trans (rho_drift_mono hδ.1 hT w))).2

lemma tendsto_good_weight {a T R : ℝ} (ha : 0 ≤ a) (hT : a ≤ T) (w : MoT.HalfPath) :
    Tendsto (fun δ => (brownGood δ a T R).indicator
      (fun w => weight δ (brownRho δ a R w T)) w)
      (𝓝[Icc 0 1] (0 : ℝ))
      (𝓝 ((brownGood 0 a T R).indicator (fun w => weight 0 (brownRho 0 a R w T)) w)) := by
  by_cases hw : w ∈ brownGood 0 a T R
  · rw [indicator_of_mem hw, weight_zero_drift]
    apply (tendsto_weight_rho hT w
      ((Real.rpow_nonneg (ha.trans hT) _).trans (hw T ⟨hT, le_rfl⟩))).congr'
    filter_upwards [self_mem_nhdsWithin (s := Icc (0 : ℝ) 1) (a := (0 : ℝ))] with δ hδ
    exact (indicator_of_mem (good_drift_mono hδ.1 hw)
      (fun w => weight δ (brownRho δ a R w T))).symm
  · rw [indicator_of_notMem hw]
    have hex : ∃ s ∈ Icc a T, brownRho 0 a R w s < barrier s := by
      by_contra! h
      exact hw h
    obtain ⟨s, hs, hlow⟩ := hex
    have hc : Continuous (fun δ : ℝ => brownRho δ a R w s) := by unfold brownRho; fun_prop
    have he : ∀ᶠ δ in 𝓝 (0 : ℝ), brownRho δ a R w s < barrier s :=
      hc.continuousAt (gt_mem_nhds hlow)
    apply tendsto_const_nhds.congr'
    filter_upwards [he.filter_mono nhdsWithin_le_nhds] with δ hδ
    exact (indicator_of_notMem (show w ∉ brownGood δ a T R from fun h => (h s hs).not_gt hδ)
      (fun w => weight δ (brownRho δ a R w T))).symm

lemma brownQ_drift_continuity {a T R : ℝ} (ha : 0 ≤ a) (hT : a ≤ T) :
    Tendsto (fun δ => brownQ δ a T R) (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 (brownQ 0 a T R)) := by
  let F : ℝ → MoT.HalfPath → ℝ := fun δ => (brownGood δ a T R).indicator
    (fun w => weight δ (brownRho δ a R w T))
  have hF : ∀ δ, AEStronglyMeasurable (F δ) brownLaw := fun δ =>
    ((continuous_weight δ).measurable.comp (measurable_rho δ a R T)).aestronglyMeasurable.indicator
      (measurableSet_good δ a T R)
  have hb : Integrable (fun w : MoT.HalfPath => 2 * (|R| + (T - a) + |w (T - a).toNNReal|)) brownLaw :=
    ((integrable_const _).add (MoT.S04L1.isPreBrownianReal_wiener.integrable_eval _).abs).const_mul 2
  have hbound : ∀ᶠ δ in 𝓝[Icc 0 1] (0 : ℝ), ∀ᵐ w ∂brownLaw,
      ‖F δ w‖ ≤ 2 * (|R| + (T - a) + |w (T - a).toNNReal|) := by
    filter_upwards [self_mem_nhdsWithin (s := Icc (0 : ℝ) 1) (a := (0 : ℝ))] with δ hδ
    apply Eventually.of_forall
    intro w
    by_cases hw : w ∈ brownGood δ a T R
    · have hr := (Real.rpow_nonneg (ha.trans hT) (1 / 8 : ℝ)).trans (hw T ⟨hT, le_rfl⟩)
      have hwgt := weight_bounds hδ.1 hr
      change ‖(brownGood δ a T R).indicator _ w‖ ≤ _
      rw [indicator_of_mem hw, Real.norm_eq_abs, abs_of_nonneg hwgt.1]
      apply hwgt.2.trans
      unfold brownRho
      have hd := mul_le_mul_of_nonneg_right hδ.2 (sub_nonneg.mpr hT)
      nlinarith [le_abs_self R, neg_le_abs (w (T - a).toNNReal)]
    · change ‖(brownGood δ a T R).indicator _ w‖ ≤ _
      rw [indicator_of_notMem hw, norm_zero]
      nlinarith [abs_nonneg R, abs_nonneg (w (T - a).toNNReal)]
  have h := tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall hF) hbound hb
    (Eventually.of_forall (tendsto_good_weight ha hT))
  have he : ∀ δ, (∫ w, F δ w ∂brownLaw) = brownQ δ a T R := fun δ =>
    integral_indicator (measurableSet_good δ a T R)
  change Tendsto (fun δ => ∫ w, F δ w ∂brownLaw) _ (𝓝 (∫ w, F 0 w ∂brownLaw)) at h
  simpa only [he] using h

end CriticalFK.P41
