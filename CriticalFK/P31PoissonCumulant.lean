import CriticalFK.P31PoissonExponential

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma integrable_bounded_real {S : Type*} [MeasurableSpace S] {M : Measure S}
    [IsFiniteMeasure M] {f : S → ℝ} (hf : Measurable f) {b : ℝ}
    (hb : ∀ x, |f x| ≤ b) : Integrable f M :=
  (integrable_const b).mono' hf.aestronglyMeasurable (ae_of_all _ hb)

lemma integrable_exp_bounded {S : Type*} [MeasurableSpace S] {M : Measure S}
    [IsFiniteMeasure M] {f : S → ℝ} (hf : Measurable f) {b : ℝ}
    (hb : ∀ x, f x ≤ b) : Integrable (fun x => Real.exp (f x)) M := by
  refine (integrable_const (Real.exp b)).mono'
    (Real.measurable_exp.comp hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simpa only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using Real.exp_le_exp.mpr (hb x)

theorem poisson_exp_original {Ω : Type*} {S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [Inhabited S] {P : Measure Ω} {M : Measure S}
    [IsFiniteMeasure M] {N : Ω → Measure S}
    (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N)
    {f : S → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, f x ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (poissonSum f (N ω))) ∂P) =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (f x) - 1) ∂M)) := by
  have hi : Integrable (fun x => Real.exp (f x)) (MoT.prb M) :=
    integrable_exp_bounded hf hb
  have he : 0 ≤ᵐ[MoT.prb M] fun x => Real.exp (f x) := ae_of_all _ fun _ => (Real.exp_pos _).le
  rw [poisson_exp_finite hN hm hf
    ((hasFiniteIntegral_iff_ofReal he).mp hi.hasFiniteIntegral).ne]
  rw [← integral_eq_lintegral_of_nonneg_ae he hi.aestronglyMeasurable]
  congr 2
  conv_rhs => rw [← MoT.S04J0.smul_prb M, integral_smul_measure,
    integral_sub hi (integrable_const (1 : ℝ))]
  simp

theorem poisson_centered_exp {Ω : Type*} {S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [Inhabited S] {P : Measure Ω} {M : Measure S}
    [IsFiniteMeasure M] {N : Ω → Measure S}
    (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N)
    {f : S → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ x, |f x| ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (poissonSum f (N ω) - ∫ x, f x ∂M)) ∂P) =
      ENNReal.ofReal (Real.exp (∫ x, (Real.exp (f x) - 1 - f x) ∂M)) := by
  have hupper : ∀ x, f x ≤ b := fun x => (le_abs_self _).trans (hb x)
  have hi : Integrable f M := integrable_bounded_real hf hb
  have he : Integrable (fun x => Real.exp (f x)) M := integrable_exp_bounded hf hupper
  have hme : Measurable fun ω => ENNReal.ofReal (Real.exp (poissonSum f (N ω))) :=
    ((Real.measurable_exp.comp (measurable_poissonSum hf)).comp hm).ennreal_ofReal
  simp_rw [sub_eq_add_neg, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_mul_const _ hme,
    poisson_exp_original hN hm hf hupper,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simpa only [sub_eq_add_neg, Pi.add_apply, Pi.neg_apply] using
    (integral_sub (he.sub (integrable_const 1)) hi).symm

end CriticalFK.P31
