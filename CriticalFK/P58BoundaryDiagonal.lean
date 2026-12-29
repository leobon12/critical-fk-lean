import CriticalFK.P58BoundaryLine
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P58.Boundary
open S32

lemma integrable_sub_kernel {K : Set ℝ} (hK : IsCompact K) {G : ℝ → ℝ}
    (mG : Measurable G) (iG : Integrable G) :
    Integrable (fun q : ℝ × ℝ => G (q.1 - q.2)) (pairVolume K) := by
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hm : AEStronglyMeasurable (fun q : ℝ × ℝ => G (q.1 - q.2)) (pairVolume K) :=
    (mG.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  apply (integrable_prod_iff' hm).mpr
  refine ⟨ae_of_all _ (fun y => (iG.comp_sub_right y).restrict), ?_⟩
  apply (integrable_const (∫ x, ‖G x‖)).mono' hm.norm.prod_swap.integral_prod_right'
  exact ae_of_all _ fun y => by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    calc
      _ ≤ ∫ x : ℝ, ‖G (x - y)‖ :=
        setIntegral_le_integral (iG.comp_sub_right y).norm (ae_of_all _ (fun _ => norm_nonneg _))
      _ = _ := integral_sub_right_eq_self (fun x : ℝ => ‖G x‖) y

def diagonalBand (n : ℝ) : Set (ℝ × ℝ) :=
  {q | ‖q.1 - q.2‖ < Real.exp (1 - n)}

lemma measurableSet_diagonalBand (n : ℝ) : MeasurableSet (diagonalBand n) :=
  measurableSet_lt (measurable_fst.sub measurable_snd).norm measurable_const

lemma tendsto_diagonal_integral {K : Set ℝ} {G : ℝ → ℝ}
    (mG : Measurable G) (iG : Integrable (fun q : ℝ × ℝ => G (q.1 - q.2)) (pairVolume K))
    (hG : ∀ z, 0 ≤ G z) (h0 : G 0 = 0) :
    Tendsto (fun n => ∫ q in diagonalBand n, G (q.1 - q.2) ∂pairVolume K) atTop (𝓝 0) := by
  have hm (n : ℝ) : AEStronglyMeasurable ((diagonalBand n).indicator
      (fun q : ℝ × ℝ => G (q.1 - q.2))) (pairVolume K) :=
    ((mG.comp (measurable_fst.sub measurable_snd)).indicator
      (measurableSet_diagonalBand n)).aestronglyMeasurable
  have hb (n : ℝ) (q : ℝ × ℝ) :
      ‖(diagonalBand n).indicator (fun q : ℝ × ℝ => G (q.1 - q.2)) q‖ ≤ G (q.1 - q.2) := by
    by_cases hq : q ∈ diagonalBand n
    · rw [indicator_of_mem hq, Real.norm_eq_abs, abs_of_nonneg (hG _)]
    · rw [indicator_of_notMem hq, norm_zero]; exact hG _
  have hl (q : ℝ × ℝ) : Tendsto (fun n => (diagonalBand n).indicator
      (fun q : ℝ × ℝ => G (q.1 - q.2)) q) atTop (𝓝 0) := by
    by_cases hq : q.1 = q.2
    · have he (n : ℝ) : (diagonalBand n).indicator
          (fun q : ℝ × ℝ => G (q.1 - q.2)) q = 0 := by
        by_cases hn : q ∈ diagonalBand n <;> simp [hn, hq, h0]
      simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))
    · have hr : 0 < ‖q.1 - q.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq)
      have he : Tendsto (fun n : ℝ => Real.exp (1 - n)) atTop (𝓝 0) := by
        simpa only [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, mul_zero, Function.comp_def] using
          (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp 1)
      apply tendsto_const_nhds.congr'
      filter_upwards [he.eventually (gt_mem_nhds hr)] with n hn
      exact (indicator_of_notMem (show q ∉ diagonalBand n from fun h => (lt_asymm h hn)) _).symm
  have ht := tendsto_integral_filter_of_dominated_convergence
    (fun q : ℝ × ℝ => G (q.1 - q.2)) (Eventually.of_forall hm)
    (Eventually.of_forall (fun n => ae_of_all _ (hb n))) iG (ae_of_all _ hl)
  simpa only [integral_indicator (measurableSet_diagonalBand _), integral_zero] using ht

end CriticalFK.P58.Boundary
