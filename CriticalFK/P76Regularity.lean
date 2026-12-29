import CriticalFK.F03Density
import CriticalFK.F03ParameterIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.P76
open F03

lemma inversionKernel_contDiffOn {A B L U : ℝ} (hA : 0 < A) (hAB : A < B)
    (hL : 0 < L) :
    ContDiffOn ℝ 1 (fun t => angleAverage (fun θ => 1/(arcSqrt A B θ+sqrt t)))
      (Ioo L U) := by
  let K : ℝ → ℝ → ℝ := fun t θ => 1 / (arcSqrt A B θ + sqrt t)
  let D : ℝ → ℝ → ℝ := fun t θ =>
    -(1 / (2 * sqrt t)) / (arcSqrt A B θ + sqrt t)^2
  have hp (t θ : ℝ) : 0 < arcSqrt A B θ + sqrt t :=
    add_pos_of_pos_of_nonneg (arcSqrt_pos hA hAB.le θ) (sqrt_nonneg t)
  have hK : Continuous (Function.uncurry K) := by
    apply Continuous.div continuous_const
      (((arcSqrt_continuous A B).comp continuous_snd).add
        (continuous_sqrt.comp continuous_fst))
    intro p
    exact (hp p.1 p.2).ne'
  have hD : ContinuousOn (Function.uncurry D) (Ioo L U ×ˢ Icc 0 (π/2)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.neg
      apply ContinuousOn.div continuousOn_const
        (continuousOn_const.mul (continuous_sqrt.comp continuous_fst).continuousOn)
      intro p hp
      exact mul_ne_zero (by norm_num) (sqrt_pos.mpr (hL.trans hp.1.1)).ne'
    · exact ((((arcSqrt_continuous A B).comp continuous_snd).add
        (continuous_sqrt.comp continuous_fst)).pow 2).continuousOn
    · intro p _
      exact pow_ne_zero 2 (hp p.1 p.2).ne'
  have hd (t : ℝ) (ht : t ∈ Ioo L U) :
      HasDerivAt (fun t => angleAverage (K t)) (angleAverage (D t)) t := by
    apply (hasDerivAt_intervalIntegral_on_open isOpen_Ioo ht
      (by positivity : (0:ℝ) ≤ π/2) hK.continuousOn hD ?_).const_mul
    intro s hs θ _
    have hh := ((hasDerivAt_sqrt (hL.trans hs.1).ne').const_add
      (arcSqrt A B θ)).inv (hp s θ).ne'
    convert! hh using 1
    funext w
    simp [K]
  let E : ℝ → ℝ → ℝ := fun t θ => D (max t L) θ
  have hE : Continuous (Function.uncurry E) := by
    unfold E D Function.uncurry
    apply Continuous.div
    · apply Continuous.neg
      apply Continuous.div continuous_const (by fun_prop)
      intro p
      exact mul_ne_zero (by norm_num)
        (sqrt_pos.mpr (hL.trans_le (le_max_right p.1 L))).ne'
    · exact (((arcSqrt_continuous A B).comp continuous_snd).add
        (continuous_sqrt.comp (continuous_fst.max continuous_const))).pow 2
    · intro p
      exact pow_ne_zero 2 (hp (max p.1 L) p.2).ne'
  have hdc : ContinuousOn (fun t => angleAverage (D t)) (Ioo L U) := by
    have hc : Continuous (fun t => angleAverage (E t)) := by
      exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hE 0 (π/2)).const_mul (2/π)
    apply hc.continuousOn.congr
    intro t ht
    simp only [E, max_eq_left ht.1.le]
  have hcd : ContDiffOn ℝ 1 (fun t => angleAverage (K t)) (Ioo L U) := by
    apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
    refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
    apply hdc.congr
    intro t ht
    exact ((hd t ht).hasDerivWithinAt.derivWithin
      (isOpen_Ioo.uniqueDiffOn t ht))
  exact hcd

/-- Interior regularity is proved from the explicit kernel; it is not an
assumption in the density construction. -/
theorem inversionDensity_contDiffOn {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    ContDiffOn ℝ 1 (inversionDensity A B) (Ioo A B) := by
  change ContDiffOn ℝ 1 (fun t => cutRoot A B t / (2*π) *
    angleAverage (fun θ => 1/(arcSqrt A B θ+sqrt t))) _
  apply ContDiffOn.mul _ (inversionKernel_contDiffOn hA hAB hA)
  apply ContDiffOn.div_const
  apply ContDiffOn.sqrt
  · exact (contDiffOn_id.sub contDiffOn_const).mul
      (contDiffOn_const.sub contDiffOn_id)
  · intro t ht
    exact (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)).ne'

end CriticalFK.P76
