import CriticalFK.P302WeldCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# P302, welding without H1, part 3: the mean over the circles about one point
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal

namespace CriticalFK.P302

theorem circleMap_eq (w : ℂ) (r θ : ℝ) : circleMap w r θ = w + Complex.polarCoord.symm (r, θ) := by
  simp [circleMap, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

/-- Polar coordinates about `z`, upper bound. -/
theorem polar_le {f : ℂ → ℝ≥0∞} (hf : Measurable f) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ t in Ioo ε (2 * ε), ∫⁻ θ in Ioo (-Real.pi) Real.pi, f (circleMap z t θ) * ENNReal.ofReal t ≤
      ∫⁻ w in ball z (2 * ε), f w := by
  set F : ℂ → ℝ≥0∞ := fun w => (ball z (2 * ε)).indicator f (z + w) with hF
  have hFm : Measurable F := (hf.indicator measurableSet_ball).comp (measurable_const_add z)
  have e1 : ∫⁻ w in ball z (2 * ε), f w = ∫⁻ w, F w := by
    rw [← lintegral_indicator measurableSet_ball]
    exact (lintegral_add_left_eq_self _ z).symm
  have hcm : Measurable fun p : ℝ × ℝ => circleMap z p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => circleMap z p.1 p.2 := by unfold circleMap; fun_prop
    exact this.measurable
  have hg : Measurable fun p : ℝ × ℝ => f (circleMap z p.1 p.2) * ENNReal.ofReal p.1 :=
    (hf.comp hcm).mul (ENNReal.measurable_ofReal.comp measurable_fst)
  have e2 : ∫⁻ t in Ioo ε (2 * ε), ∫⁻ θ in Ioo (-Real.pi) Real.pi, f (circleMap z t θ) * ENNReal.ofReal t =
      ∫⁻ p in Ioo ε (2 * ε) ×ˢ Ioo (-Real.pi) Real.pi, f (circleMap z p.1 p.2) * ENNReal.ofReal p.1 := by
    rw [Measure.volume_eq_prod, setLIntegral_prod _ hg.aemeasurable]
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm, e2, ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo),
    ← lintegral_indicator polarCoord.open_target.measurableSet]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ Ioo ε (2 * ε) ×ˢ Ioo (-Real.pi) Real.pi
  · have h1 : p ∈ polarCoord.target := by
      rw [polarCoord_target]; exact ⟨hε.trans hp.1.1, hp.2⟩
    rw [indicator_of_mem hp, indicator_of_mem h1, hF, smul_eq_mul, mul_comm]
    have h2 : z + Complex.polarCoord.symm p = circleMap z p.1 p.2 := (circleMap_eq z p.1 p.2).symm
    have h3 : circleMap z p.1 p.2 ∈ ball z (2 * ε) := by
      have h4 := circleMap_mem_sphere z (hε.trans hp.1.1).le p.2
      exact mem_ball.2 ((mem_sphere.1 h4).trans_lt hp.1.2)
    simp only [h2, indicator_of_mem h3]
    exact le_rfl
  · rw [indicator_of_notMem hp]; exact zero_le

/-- **The image of one disk.** The pieces `e i` cover the part of `c` in `B(z,2ε)`. -/
theorem disk_le {Ω c : Set ℂ} {S : ℂ → ℂ} (hS : ContinuousOn S Ω) (hi : InjOn S Ω) (hG : IsOpen (Ω \ c))
    (hd : DifferentiableOn ℂ S (Ω \ c)) {z : ℂ} {ε : ℝ} (hε : 0 < ε) (hB : ball z (2 * ε) ⊆ Ω) {ι : Type*} (s : Finset ι)
    (e : ι → Set ℂ) (he : c ∩ ball z (2 * ε) ⊆ ⋃ i ∈ s, e i) :
    ENNReal.ofReal ε * ediam (S '' ball z ε) ≤
      (∫⁻ w in ball z (2 * ε), (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) w) +
        ENNReal.ofReal ε * ∑ i ∈ s, ediam (S '' e i) := by
  have hf : Measurable ((Ω \ c).indicator fun w => ‖deriv S w‖ₑ) :=
    (measurable_deriv S).enorm.indicator hG.measurableSet
  have hvol : volume (Ioo ε (2 * ε)) = ENNReal.ofReal ε := by rw [Real.volume_Ioo]; congr 1; ring
  have hpt : ∀ t ∈ Ioo ε (2 * ε), ediam (S '' ball z ε) ≤
      (∫⁻ θ in Ioo (-Real.pi) Real.pi, (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) (circleMap z t θ) * ENNReal.ofReal t) +
        ∑ i ∈ s, ediam (S '' e i) := by
    intro t ht
    have h1 : closedBall z t ⊆ ball z (2 * ε) := closedBall_subset_ball ht.2
    have h2 : sphere z t ⊆ ball z (2 * ε) := sphere_subset_closedBall.trans h1
    refine (ediam_mono (image_mono (ball_subset_ball ht.1.le))).trans ((ediam_ball_le hS hi (h1.trans hB)).trans ?_)
    exact circle_le hG hd (hε.trans ht.1) (h2.trans hB) (hS.mono (h2.trans hB)) s e
      ((inter_subset_inter_right _ h2).trans he)
  calc ENNReal.ofReal ε * ediam (S '' ball z ε) = ∫⁻ _ in Ioo ε (2 * ε), ediam (S '' ball z ε) := by
        rw [setLIntegral_const, hvol, mul_comm]
    _ ≤ ∫⁻ t in Ioo ε (2 * ε), ((∫⁻ θ in Ioo (-Real.pi) Real.pi,
          (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) (circleMap z t θ) * ENNReal.ofReal t) + ∑ i ∈ s, ediam (S '' e i)) :=
        setLIntegral_mono' measurableSet_Ioo hpt
    _ = (∫⁻ t in Ioo ε (2 * ε), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          (Ω \ c).indicator (fun w => ‖deriv S w‖ₑ) (circleMap z t θ) * ENNReal.ofReal t) +
          ENNReal.ofReal ε * ∑ i ∈ s, ediam (S '' e i) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, hvol, mul_comm (ENNReal.ofReal ε)]
    _ ≤ _ := add_le_add (polar_le hf z hε) le_rfl

end CriticalFK.P302
