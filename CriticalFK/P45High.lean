import CriticalFK.P41Measurability
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P45
open S31

lemma rho_height (a R K s : ℝ) (w : MoT.HalfPath) :
    brownRho 0 a R w s = brownRho 0 a (R-K) w s + K := by
  simp only [brownRho, zero_mul, add_zero]
  ring

lemma barrier_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ barrier s := Real.rpow_nonneg hs _

lemma high_q_bound (h1 : S31.B1_Harmonic) (h2 : S31.B2_LateVisits) :
    ∀ a ≥ 1, ∃ H ≥ 1, ∀ R ≥ H, ∀ T ≥ a, R ≤ brownQ 0 a T R := by
  obtain ⟨C, hC, hlate⟩ := h2
  intro a ha
  have hlim : Tendsto (fun v : ℝ => C * v ^ (-1/8 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := C)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1/8)) using 1 <;> norm_num
  obtain ⟨v, hv, hsmall⟩ := ((eventually_ge_atTop (2*a+2)).and
    ((tendsto_order.mp hlim).2 (1/2) (by norm_num))).exists
  have hv0 : 0 ≤ v := by linarith
  let K := barrier v
  have hK : 0 ≤ K := barrier_nonneg hv0
  refine ⟨4*K+1, by linarith, fun R hR T hT => ?_⟩
  have hRa : 0 < R-K := by linarith
  have hR0 : 0 < R := by linarith
  let D := brownAlive 0 a T (R-K)
  let f := fun w => weight 0 (brownRho 0 a R w T)
  have hD : MeasurableSet D := P41.measurableSet_alive _ _ _ _
  have hg := P41.measurableSet_good 0 a T R
  have hi : Integrable f brownLaw := P41.integrable_weight_rho _ _ _ _
  have hlower : 2*(R-K) ≤ ∫ w in D, f w ∂brownLaw := by
    have hh := h1 0 (by norm_num) a (by linarith) T hT (R-K) hRa
    simp only [weight, ↓reduceIte] at hh
    rw [← hh]
    apply setIntegral_mono_on ((P41.integrable_rho 0 a (R-K) T).const_mul 2).integrableOn
      hi.integrableOn hD
    intro w _
    simp only [f, weight, ↓reduceIte, rho_height a R K T w]
    linarith
  have hnonneg : ∀ w ∈ brownAlive 0 a T R, 0 ≤ f w := by
    intro w hw
    simp only [f, weight, ↓reduceIte]
    exact mul_nonneg (by norm_num) (hw T ⟨hT, le_rfl⟩).le
  have hD_alive : D ⊆ brownAlive 0 a T R := by
    intro w hw s hs
    rw [rho_height a R K s w]
    exact add_pos_of_pos_of_nonneg (hw s hs) hK
  by_cases hvT : v ≤ T
  · have hb := P41.measurableSet_bad 0 a v T R
    have hcover : D ⊆ brownGood 0 a T R ∪ brownBad 0 a v T R := by
      intro w hw
      by_cases hbad : w ∈ brownBad 0 a v T R
      · exact Or.inr hbad
      · left
        intro s hs
        rcases le_total s v with hsv | hvs
        · have hk : barrier s ≤ K := P41.barrier_mono (by linarith [hs.1]) hsv
          rw [rho_height a R K s w]
          linarith [hw s hs]
        · by_contra h
          exact hbad ⟨hD_alive hw, s, ⟨hvs, hs.2⟩, lt_of_not_ge h⟩
    have hsum : (∫ w in D, f w ∂brownLaw) ≤ brownQ 0 a T R +
        ∫ w in brownBad 0 a v T R, f w ∂brownLaw := by
      rw [brownQ, ← integral_indicator hD, ← integral_indicator hg,
        ← integral_indicator hb, ← integral_add (hi.indicator hg) (hi.indicator hb)]
      apply integral_mono_ae (hi.indicator hD) ((hi.indicator hg).add (hi.indicator hb))
      exact ae_of_all _ fun w => by
        simp only [Pi.add_apply]
        have hfg : 0 ≤ (brownGood 0 a T R).indicator f w :=
          indicator_nonneg (fun w hw => hnonneg w (P41.good_subset_alive (by linarith) hw)) w
        have hfb : 0 ≤ (brownBad 0 a v T R).indicator f w :=
          indicator_nonneg (fun w hw => hnonneg w hw.1) w
        by_cases hw : w ∈ D
        · rw [indicator_of_mem hw]
          rcases hcover hw with hg' | hb'
          · rw [indicator_of_mem hg']; linarith
          · rw [indicator_of_mem hb']; linarith
        · rw [indicator_of_notMem hw]
          exact add_nonneg hfg hfb
    have hl := hlate a (by linarith) v hv T hvT 0 (by norm_num) R hR0
    change (∫ w in brownBad 0 a v T R, f w ∂brownLaw) ≤ _ at hl
    have hc : C*(1+R)*v^(-1/8 : ℝ) ≤ (1+R)/2 := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ 1+R by linarith)]
    linarith
  · have hsub : D ⊆ brownGood 0 a T R := by
      intro w hw s hs
      have hk : barrier s ≤ K := P41.barrier_mono (by linarith [hs.1])
        (hs.2.trans (le_of_not_ge hvT))
      rw [rho_height a R K s w]
      linarith [hw s hs]
    have hq : (∫ w in D, f w ∂brownLaw) ≤ brownQ 0 a T R := by
      apply setIntegral_mono_set hi.integrableOn
      · filter_upwards [ae_restrict_mem hg] with w hw
        exact hnonneg w (P41.good_subset_alive (by linarith) hw)
      · exact ae_of_all _ fun w => hsub (a := w)
    linarith

end CriticalFK.P45
