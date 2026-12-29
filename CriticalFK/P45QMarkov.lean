import CriticalFK.P45Markov

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31 MoT.S04L1

lemma q_nonneg {a T : ℝ} (ha : 0 < a) (hT : a ≤ T) (R : ℝ) :
    0 ≤ brownQ 0 a T R := by
  apply setIntegral_nonneg (P41.measurableSet_good _ _ _ _)
  intro w hw
  simp only [weight, ↓reduceIte]
  exact mul_nonneg (by norm_num) (P41.good_subset_alive ha hw T ⟨hT, le_rfl⟩).le

lemma q_zero_nonpos {a T R : ℝ} (ha : 0 < a) (hT : a ≤ T) (hR : R ≤ 0) :
    brownQ 0 a T R = 0 := by
  rw [brownQ, ← integral_indicator (P41.measurableSet_good _ _ _ _)]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_wiener_zero] with w hw
  apply indicator_of_notMem
  intro hg
  have hp := P41.good_subset_alive ha hg a ⟨le_rfl, hT⟩
  simp only [brownRho, sub_self, Real.toNNReal_zero, hw, sub_zero, zero_mul, add_zero] at hp
  exact (not_lt.mpr hR) hp

lemma q_upper (h1 : S31.B1_Harmonic) {a T : ℝ} (ha : 0 < a) (hT : a ≤ T) (R : ℝ) :
    brownQ 0 a T R ≤ 2 * max 0 R := by
  rcases le_or_gt R 0 with hR | hR
  · rw [q_zero_nonpos ha hT hR]
    positivity
  · have hh := h1 0 (by norm_num) a ha.le T hT R hR
    simp only [weight, ↓reduceIte] at hh
    rw [max_eq_right hR.le, ← hh]
    simp only [brownQ, P41.weight_zero_drift]
    apply setIntegral_mono_set ((P41.integrable_rho 0 a R T).const_mul 2).integrableOn
    · filter_upwards [ae_restrict_mem (P41.measurableSet_alive 0 a T R)] with w hw
      exact mul_nonneg (by norm_num) (hw T ⟨hT, le_rfl⟩).le
    · exact ae_of_all _ fun w hw => P41.good_subset_alive ha hw

lemma integrable_q_rho (h1 : S31.B1_Harmonic) {a u T R : ℝ}
    (hu : 0 < u) (huT : u ≤ T) :
    Integrable (fun w => brownQ 0 u T (brownRho 0 a R w u)) brownLaw := by
  refine ((P41.integrable_rho 0 a R u).abs.const_mul 2).mono'
    ((P41.measurable_brownQ 0 u T).comp (P41.measurable_rho 0 a R u)).aestronglyMeasurable ?_
  exact ae_of_all _ fun w => by
    rw [Real.norm_eq_abs, abs_of_nonneg (q_nonneg hu huT _)]
    refine (q_upper h1 hu huT _).trans ?_
    gcongr
    exact max_le (abs_nonneg _) (le_abs_self _)

lemma q_markov {a u T R : ℝ} (hau : a ≤ u) (huT : u ≤ T) :
    brownQ 0 a T R = ∫ w in brownGood 0 a u R,
      brownQ 0 u T (brownRho 0 a R w u) ∂brownLaw := by
  let B : Set (ℝ × MoT.HalfPath) := {p | p.2 ∈ brownGood 0 u T p.1}
  let G : ℝ × MoT.HalfPath → ℝ := B.indicator
    (fun p => weight 0 (brownRho 0 u p.1 p.2 T))
  have hB : MeasurableSet B := (P41.isClosed_good 0 u T).measurableSet
  have hG : Measurable G :=
    ((P41.continuous_weight 0).measurable.comp (P41.continuous_rho 0 u T).measurable).indicator hB
  have he : (brownGood 0 a u R).indicator
      (fun w => G (brownRho 0 a R w u, incr (u-a).toNNReal w)) =
      (brownGood 0 a T R).indicator (fun w => weight 0 (brownRho 0 a R w T)) := by
    funext w
    by_cases hw : w ∈ brownGood 0 a T R
    · have hh := (good_split hau huT w).mp hw
      rw [indicator_of_mem hh.1, indicator_of_mem hw]
      have hhB : (brownRho 0 a R w u, incr (u-a).toNNReal w) ∈ B := hh.2
      simp only [G, indicator_of_mem hhB, rho_restart w hau huT]
    · rw [indicator_of_notMem hw]
      by_cases hp : w ∈ brownGood 0 a u R
      · rw [indicator_of_mem hp]
        have hn : (brownRho 0 a R w u, incr (u-a).toNNReal w) ∉ B :=
          fun hf => hw ((good_split hau huT w).mpr ⟨hp, hf⟩)
        exact indicator_of_notMem hn _
      · rw [indicator_of_notMem hp]
  have hh := setIntegral_restart (δ := 0) (a := a) (u := u) (R := R)
    (P41.measurableSet_good 0 a u R) (good_stop le_rfl) hG (by
      rw [he]
      exact (P41.integrable_weight_rho 0 a R T).indicator (P41.measurableSet_good _ _ _ _))
  rw [← integral_indicator (P41.measurableSet_good 0 a u R), he,
    integral_indicator (P41.measurableSet_good 0 a T R)] at hh
  exact hh.trans (setIntegral_congr_fun (P41.measurableSet_good _ _ _ _) fun w _ =>
    integral_indicator (P41.measurableSet_good 0 u T _))

lemma q_antitone (h1 : S31.B1_Harmonic) {a u T R : ℝ}
    (ha : 0 < a) (hau : a ≤ u) (huT : u ≤ T) :
    brownQ 0 a T R ≤ brownQ 0 a u R := by
  rw [q_markov hau huT]
  apply setIntegral_mono_on (integrable_q_rho h1 (ha.trans_le hau) huT).integrableOn
    (P41.integrable_weight_rho 0 a R u).integrableOn (P41.measurableSet_good _ _ _ _)
  intro w hw
  have hp := P41.good_subset_alive ha hw u ⟨hau, le_rfl⟩
  simpa only [max_eq_right hp.le, P41.weight_zero_drift] using
    q_upper h1 (ha.trans_le hau) huT (brownRho 0 a R w u)

end CriticalFK.P45
