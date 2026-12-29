import CriticalFK.P61BoundaryCellMoments
import CriticalFK.P61BoundaryKilledMean
import CriticalFK.P56Regularity

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

lemma good_zero_bounds {U : Window} {n T : ℝ} (hT0 : 0 ≤ T) (hT : n ≤ T)
    (b : ℝ) (h : Fld U) (x : ℝ) :
    0 ≤ goodDensity b n 0 T h x ∧ goodDensity b n 0 T h x ≤
      exponential criticalExponent T h x * S31.weight 0 (max 0 (deficit b h x T)) := by
  have hw : 0 ≤ exponential criticalExponent T h x * S31.weight 0 (max 0 (deficit b h x T)) := by
    simp only [S31.weight, ite_true]
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (by norm_num) (le_max_left _ _))
  unfold goodDensity S32.Kernel.goodDensity
  split_ifs with hg
  · have hd : 0 ≤ deficit b h x T :=
      (Real.rpow_nonneg hT0 _).trans (hg T ⟨hT, le_rfl⟩)
    simpa only [sub_zero, max_eq_right hd] using ⟨(weighted_zero_bound b T h x hd).1, le_rfl⟩
  · exact ⟨le_rfl, hw⟩

lemma truncated_split_le {U : Window} {a n T : ℝ} (hT0 : 0 ≤ T) (hT : n ≤ T)
    (b : ℝ) (h : Fld U) (x : ℝ) :
    truncatedDensity b a 0 T h x ≤ goodDensity b n 0 T h x + badDensity b a n 0 T h x := by
  have hg0 := (good_zero_bounds hT0 hT b h x).1
  by_cases ha : aliveEvent b a T h x
  · by_cases hg : goodEvent b n T h x <;>
      simp [truncatedDensity, S32.Kernel.truncatedDensity, goodDensity, S32.Kernel.goodDensity, badDensity, S32.Kernel.badDensity, ha, hg]
  · simpa only [truncatedDensity, S32.Kernel.truncatedDensity, badDensity, S32.Kernel.badDensity, ha, false_and, ite_false, add_zero] using hg0

lemma good_square_bound (hC : C3_Domination) {z : ℝ} {r : ℝ} {K : Set ℝ}
    {a b n : ℝ} (hA : Admissible z r K a) (hb : 0 < b) (hn : 2*a+2 ≤ n)
    {f : C(ℝ, ℝ)} (hf : NonnegTest K f) (hf1 : ∀ x, f x ≤ 1) :
    ∃ B ≥ 0, ∀ T ≥ 2*n,
      Integrable (fun h => mass f (goodDensity b n 0 T) h ^ 2) (S01.diskLaw z r) ∧
      (∫ h, mass f (goodDensity b n 0 T) h ^ 2 ∂S01.diskLaw z r) ≤ B := by
  obtain ⟨H, ε, _, hH⟩ := hC z r K a hA b hb
  refine ⟨∫ q, H n q ∂pairVolume K, integral_nonneg (hH n hn).1, ?_⟩
  intro T hT
  have hdiam : ∀ (j : Fin 1), ∀ x ∈ tsupport f, ∀ y ∈ tsupport f,
      ‖x-y‖ ≤ Metric.diam K := by
    intro j x hx y hy
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hA.2.1.isBounded
      (hf.1 hx) (hf.1 hy)
  have Hm := cell_moment_bound P56.A3_Regularity_of hA hn hT (hH n hn).2.1 (hH n hn).1
    (fun x hx y hy hxy => by
      simpa only [density, S32.Kernel.density] using
        (hH n hn).2.2.2.2 x hx y hy hxy (some 0) (some 0)
          (by intro δ hδ; cases Option.some.inj hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩)
          (by intro δ hδ; cases Option.some.inj hδ; exact ⟨le_rfl, gapMax_mem.1.le⟩)
          T hT T hT) (fun _ : Fin 1 => f) (fun _ => hf)
      (by simpa using hf1) (Metric.diam K) hdiam
  simp only [Fin.sum_univ_one] at Hm
  exact ⟨Hm.1, Hm.2.trans (setIntegral_le_integral (hH n hn).2.1
    (ae_of_all _ (hH n hn).1))⟩

end CriticalFK.P61.Boundary
