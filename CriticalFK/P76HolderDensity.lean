import CriticalFK.P76Regularity
import CriticalFK.P76Geometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
open Real MeasureTheory Set
open scoped NNReal Topology

namespace CriticalFK.P76
open F03

lemma inversionDensity_nonneg (A B t : ℝ) : 0 ≤ inversionDensity A B t := by
  unfold inversionDensity cutRoot angleAverage
  apply mul_nonneg (by positivity)
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro θ _
  unfold arcSqrt
  positivity

lemma abs_sub_sq_le_abs_sq_sub_sq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |u-v|^2 ≤ |u^2-v^2| := by
  rcases le_total u v with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (by nlinarith : u^2-v^2 ≤ 0)]
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (by nlinarith : 0 ≤ u^2-v^2)]
    nlinarith

lemma holder_of_square_lipschitz {f : ℝ → ℝ} {s : Set ℝ} {K : ℝ≥0}
    (hn : ∀ x ∈ s, 0 ≤ f x) (hK : LipschitzOnWith K (fun x => f x^2) s) :
    ∀ x ∈ s, ∀ y ∈ s, |f x-f y| ≤ sqrt K*sqrt |x-y| := by
  intro x hx y hy
  have h := hK.dist_le_mul x hx y hy
  simp only [Real.dist_eq] at h
  have hs := (abs_sub_sq_le_abs_sq_sub_sq (hn x hx) (hn y hy)).trans h
  have he : (sqrt K*sqrt |x-y|)^2 = K*|x-y| := by
    rw [mul_pow, sq_sqrt K.coe_nonneg, sq_sqrt (abs_nonneg _)]
  nlinarith [mul_nonneg (sqrt_nonneg (K:ℝ)) (sqrt_nonneg |x-y|), abs_nonneg (f x-f y)]

lemma inversionDensity_sq_contDiffOn {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ContDiffOn ℝ 1 (fun t => inversionDensity A B t ^ 2) (Icc A B) := by
  have hkernel := inversionKernel_contDiffOn (U := B+1) hA hAB
    (show 0 < A/2 by linarith)
  have hsub : Icc A B ⊆ Ioo (A/2) (B+1) := by
    intro t ht
    constructor <;> linarith [ht.1, ht.2]
  have hcd : ContDiffOn ℝ 1 (fun t => ((t-A)*(B-t))/(2*π)^2 *
      angleAverage (fun θ => 1/(arcSqrt A B θ+sqrt t))^2) (Icc A B) := by
    exact (((contDiffOn_id.sub contDiffOn_const).mul
      (contDiffOn_const.sub contDiffOn_id)).div_const _).mul
        ((hkernel.mono hsub).pow 2)
  apply hcd.congr
  intro t ht
  unfold inversionDensity cutRoot
  rw [mul_pow, div_pow, sq_sqrt (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))]

theorem inversionDensity_holder {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc A B, ∀ s ∈ Icc A B,
      |inversionDensity A B t-inversionDensity A B s| ≤ C*sqrt |t-s| := by
  obtain ⟨K, hK⟩ := (inversionDensity_sq_contDiffOn hA hAB).exists_lipschitzOnWith
    (by norm_num) (convex_Icc A B) isCompact_Icc
  refine ⟨sqrt K, sqrt_nonneg _, holder_of_square_lipschitz ?_ hK⟩
  intro t ht
  exact inversionDensity_nonneg A B t

theorem originalDensity_sq_contDiffOn {A B q : ℝ} (hA : 0 < A) (hAB : A < B) :
    ContDiffOn ℝ 1 (fun y => inversionDensity A B ((q-y)^2)^2)
      (Icc (q-sqrt B) (q-sqrt A)) := by
  apply (inversionDensity_sq_contDiffOn hA hAB).comp
    ((contDiffOn_const.sub contDiffOn_id).pow 2)
  intro y hy
  have hlo : sqrt A ≤ q-y := by linarith [hy.2]
  have hhi : q-y ≤ sqrt B := by linarith [hy.1]
  change A ≤ (q-y)^2 ∧ (q-y)^2 ≤ B
  constructor
  · nlinarith [sq_sqrt hA.le, sqrt_nonneg A]
  · nlinarith [sq_sqrt (hA.trans hAB).le, sqrt_nonneg A]

theorem originalDensity_holder {A B q : ℝ} (hA : 0 < A) (hAB : A < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ Icc (q-sqrt B) (q-sqrt A),
      ∀ w ∈ Icc (q-sqrt B) (q-sqrt A),
      |inversionDensity A B ((q-y)^2)-inversionDensity A B ((q-w)^2)| ≤ C*sqrt |y-w| := by
  obtain ⟨K, hK⟩ := (originalDensity_sq_contDiffOn (q := q) hA hAB).exists_lipschitzOnWith
    (by norm_num) (convex_Icc _ _) isCompact_Icc
  refine ⟨sqrt K, sqrt_nonneg _, holder_of_square_lipschitz ?_ hK⟩
  intro y hy
  exact inversionDensity_nonneg A B ((q-y)^2)

def clampInterval (a b y : ℝ) : ℝ := max a (min b y)

lemma clampInterval_mem {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    clampInterval a b y ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩

lemma clampInterval_eq {a b y : ℝ} (hy : y ∈ Icc a b) : clampInterval a b y = y := by
  simp [clampInterval, min_eq_right hy.2, max_eq_right hy.1]

lemma clampInterval_dist_le (a b y w : ℝ) :
    |clampInterval a b y-clampInterval a b w| ≤ |y-w| := by
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, id_eq, clampInterval] using
    ((LipschitzWith.id.const_min b).const_max a).dist_le_mul y w

theorem holder_clamp {a b C : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hh : ∀ y ∈ Icc a b, ∀ w ∈ Icc a b, |f y-f w| ≤ C*sqrt |y-w|) :
    ∀ y w, |f (clampInterval a b y)-f (clampInterval a b w)| ≤ C*sqrt |y-w| := by
  intro y w
  exact (hh _ (clampInterval_mem hab y) _ (clampInterval_mem hab w)).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (clampInterval_dist_le a b y w)) hC)

lemma clamped_eq_zero_outside {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (ha : f a = 0) (hb : f b = 0) {y : ℝ} (hy : y ∉ Icc a b) :
    f (clampInterval a b y) = 0 := by
  by_cases hay : a ≤ y
  · have hby : b ≤ y := le_of_lt (lt_of_not_ge (fun hyb => hy ⟨hay, hyb⟩))
    simp [clampInterval, min_eq_left hby, max_eq_right hab, hb]
  · have hya : y ≤ a := le_of_lt (lt_of_not_ge hay)
    simp [clampInterval, min_eq_right (hya.trans hab), max_eq_left hya, ha]

end CriticalFK.P76
