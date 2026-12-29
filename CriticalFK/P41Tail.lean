import CriticalFK.P41Continuity
import CriticalFK.P41Markov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31

lemma elapsed_add {a v T : ℝ} (hav : a ≤ v) (hvT : v ≤ T) :
    (v - a).toNNReal + (T - v).toNNReal = (T - a).toNNReal := by
  apply NNReal.eq
  simp only [NNReal.coe_add, Real.coe_toNNReal _ (sub_nonneg.mpr hav),
    Real.coe_toNNReal _ (sub_nonneg.mpr hvT),
    Real.coe_toNNReal _ (sub_nonneg.mpr (hav.trans hvT))]
  ring

lemma integral_good_prefix {δ a v T R : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (hav : a ≤ v) (hvT : v ≤ T) :
    (∫ w in brownGood δ a v R ∩ brownAlive δ a T R,
      weight δ (brownRho δ a R w T) ∂brownLaw) = brownQ δ a v R := by
  have hT := hav.trans hvT
  simp_rw [rho_eq_path (δ := δ) (a := a) (R := R) (s := T) _ hT]
  rw [good_eq_preimage hav, alive_eq_preimage hT, ← preimage_inter]
  rw [path_event_integral δ R _ ((measurableSet_goodPath a _).inter
    (MoT.S04L1.measurableSet_alive _)) (continuous_weight δ).measurable
    (fun w hw => (weight_bounds hδ (hw.2 _ le_rfl).le).1)]
  rw [← elapsed_add hav hvT, E1_weight_prefix hδ _ _ (measurableSet_goodPath a _)
    (goodPath_stop a _) (goodPath_alive ha _)]
  unfold brownQ
  simp_rw [rho_eq_path (δ := δ) (a := a) (R := R) (s := v) _ hav]
  rw [good_eq_preimage hav, path_event_integral δ R _ (measurableSet_goodPath a _)
    (continuous_weight δ).measurable
    (fun w hw => (weight_bounds hδ (goodPath_alive ha _ hw _ le_rfl).le).1)]

lemma good_difference_subset_bad {δ a v T R : ℝ} (hav : a ≤ v) (hvT : v ≤ T) :
    (brownGood δ a v R ∩ brownAlive δ a T R) \ brownGood δ a T R ⊆ brownBad δ a v T R := by
  rintro w ⟨⟨hg, hal⟩, hbad⟩
  refine ⟨hal, ?_⟩
  change ∃ s ∈ Icc v T, brownRho δ a R w s < barrier s
  by_contra! h
  apply hbad
  intro s hs
  rcases le_total s v with hsv | hvs
  · exact hg s ⟨hs.1, hsv⟩
  · exact h s ⟨hvs, hs.2⟩

lemma brownQ_difference {δ a v T R : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (hav : a ≤ v) (hvT : v ≤ T) :
    0 ≤ brownQ δ a v R - brownQ δ a T R ∧
    brownQ δ a v R - brownQ δ a T R ≤
      ∫ w in brownBad δ a v T R, weight δ (brownRho δ a R w T) ∂brownLaw := by
  let A := brownGood δ a v R ∩ brownAlive δ a T R
  let B := brownGood δ a T R
  have hmA : MeasurableSet A := (measurableSet_good δ a v R).inter (measurableSet_alive δ a T R)
  have hmB : MeasurableSet B := measurableSet_good δ a T R
  have hBA : B ⊆ A := fun w hw => ⟨good_mono hvT hw, good_subset_alive ha hw⟩
  have hdiff : brownQ δ a v R - brownQ δ a T R =
      ∫ w in A \ B, weight δ (brownRho δ a R w T) ∂brownLaw := by
    rw [integral_diff hmB (integrable_weight_rho δ a R T).integrableOn hBA]
    rw [integral_good_prefix hδ ha hav hvT]
    rfl
  rw [hdiff]
  constructor
  · apply setIntegral_nonneg (hmA.diff hmB)
    intro w hw
    exact (weight_bounds hδ (hw.1.2 T ⟨hav.trans hvT, le_rfl⟩).le).1
  · apply setIntegral_mono_set (integrable_weight_rho δ a R T).restrict
    · filter_upwards [ae_restrict_mem (measurableSet_bad δ a v T R)] with w hw
      exact (weight_bounds hδ (hw.1 T ⟨hav.trans hvT, le_rfl⟩).le).1
    · exact Eventually.of_forall (good_difference_subset_bad hav hvT)

lemma brownQ_antitone {δ a R : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a) :
    AntitoneOn (fun T => brownQ δ a T R) (Ici a) := by
  intro v hv T hT hvT
  exact sub_nonneg.mp (brownQ_difference hδ ha hv hvT).1

/-- B3a: finite-horizon continuity and a uniform horizon tail. -/
theorem uniformTail_of_lateVisits (h : S31.B2_LateVisits) : S31.B3_UniformTail := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha T hT δ hδ R hR
    exact ⟨brownQ_nonneg hδ.1 (by linarith) hT,
      brownQ_le hδ (by linarith) hT hR⟩
  · intro a ha v hv R hR
    exact brownQ_drift_continuity (by linarith) hv.le
  · obtain ⟨C, hC, h⟩ := h
    refine ⟨C, hC, ?_⟩
    intro a ha v hv T hT δ hδ R hR
    have hav : a ≤ v := by linarith
    rcases hR.eq_or_lt with rfl | hR
    · rw [brownQ_eq_zero (by linarith) (hav.trans hT) le_rfl,
        brownQ_eq_zero (by linarith) hav le_rfl, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg hC.le (by norm_num)) (Real.rpow_nonneg (by linarith) _)
    · have hd := brownQ_difference hδ.1 (by linarith) hav hT (R := R)
      rw [abs_sub_comm, abs_of_nonneg hd.1]
      exact hd.2.trans (h a (by linarith) v hv T hT δ hδ R hR)

end CriticalFK.P41
