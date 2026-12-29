import CriticalFK.P1079Transport
import CriticalFK.P202Fibre

/-! P1307: the bounded Gaussian characters: continuity, measurability, splitting. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal
namespace CriticalFK.P1307

theorem continuous_chr : Continuous fun q : ℝ × ℝ => charGaussian q.1 q.2 := by
  unfold charGaussian; fun_prop

theorem continuous_cis : Continuous cis := by unfold cis; fun_prop

/-- The bounded character. -/
def chr (m v : ℝ) : ℂ := P1079.cap (charGaussian m v)

theorem chr_eq (m : ℝ) {v : ℝ} (hv : 0 ≤ v) : chr m v = charGaussian m v :=
  P1079.cap_eq (P202.norm_charGaussian_le m hv)

theorem norm_chr (m v : ℝ) : ‖chr m v‖ ≤ 1 := P1079.norm_cap _

theorem measurable_chr {X : Type} [MeasurableSpace X] {m v : X → ℝ} (hm : Measurable m)
    (hv : Measurable v) : Measurable fun x => chr (m x) (v x) :=
  P1079.measurable_cap.comp (continuous_chr.measurable.comp (hm.prodMk hv))

theorem norm_diff (a m v : ℝ) : ‖cis a - chr m v‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖cis a‖ = 1 := Complex.norm_exp_ofReal_mul_I a
  linarith [norm_chr m v]

theorem tendsto_diff {a m v : ℕ → ℝ} {a0 m0 v0 : ℝ} (ha : Tendsto a atTop (𝓝 a0))
    (hm : Tendsto m atTop (𝓝 m0)) (hv : Tendsto v atTop (𝓝 v0)) (h : ∀ n, 0 ≤ v n) :
    Tendsto (fun n => cis (a n) - chr (m n) (v n)) atTop (𝓝 (cis a0 - chr m0 v0)) := by
  rw [chr_eq m0 (ge_of_tendsto' hv h)]
  simp only [fun n => chr_eq (m n) (h n)]
  have h1 : Tendsto (fun n => cis (a n)) atTop (𝓝 (cis a0)) := (continuous_cis.tendsto a0).comp ha
  have h2 : Tendsto (fun n => charGaussian (m n) (v n)) atTop (𝓝 (charGaussian m0 v0)) :=
    Tendsto.comp (g := fun q : ℝ × ℝ => charGaussian q.1 q.2) (f := fun n => (m n, v n))
      (continuous_chr.tendsto (m0, v0)) (hm.prodMk_nhds hv)
  exact h1.sub h2

/-- Splitting the vanishing integral of a difference. -/
theorem split_int {X : Type} [MeasurableSpace X] {μ : Measure X} {A : Set X}
    [IsFiniteMeasure (μ.restrict A)] {a m v : X → ℝ} (ha : Measurable a) (hm : Measurable m)
    (hv : Measurable v)
    (hv0 : ∀ᵐ x ∂μ.restrict A, 0 ≤ v x) :
    (∫ x in A, (cis (a x) - chr (m x) (v x)) ∂μ = 0) ↔
      ∫ x in A, cis (a x) ∂μ = ∫ x in A, charGaussian (m x) (v x) ∂μ := by
  have h1 : Integrable (fun x => cis (a x)) (μ.restrict A) :=
    Integrable.of_bound (continuous_cis.measurable.comp ha).aestronglyMeasurable 1
      (ae_of_all _ fun x => (Complex.norm_exp_ofReal_mul_I _).le)
  have h2 : Integrable (fun x => chr (m x) (v x)) (μ.restrict A) :=
    Integrable.of_bound (measurable_chr hm hv).aestronglyMeasurable 1 (ae_of_all _ fun x => norm_chr _ _)
  have h3 : ∫ x in A, chr (m x) (v x) ∂μ = ∫ x in A, charGaussian (m x) (v x) ∂μ :=
    integral_congr_ae (hv0.mono fun x hx => chr_eq _ hx)
  rw [integral_sub h1 h2, h3, sub_eq_zero]

end CriticalFK.P1307
