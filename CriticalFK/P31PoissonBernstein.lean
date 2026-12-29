import CriticalFK.P31PoissonCumulant
import CriticalFK.P31Bernstein

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

theorem poisson_bernstein_mgf {Ω : Type*} {S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [Inhabited S] {P : Measure Ω} {M : Measure S}
    [IsFiniteMeasure M] {N : Ω → Measure S}
    (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N)
    {f : S → ℝ} (hf : Measurable f) {b : ℝ} (hb : 0 ≤ b) (hb3 : b < 3)
    (hfbound : ∀ x, |f x| ≤ b) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (poissonSum f (N ω) - ∫ x, f x ∂M)) ∂P) ≤
      ENNReal.ofReal (Real.exp ((∫ x, (f x) ^ 2 ∂M) / (2 * (1 - b / 3)))) := by
  rw [poisson_centered_exp hN hm hf hfbound]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hi := integrable_bounded_real (M := M) hf hfbound
  have he := integrable_exp_bounded (M := M) hf
    (fun x => (le_abs_self _).trans (hfbound x))
  have hsq : Integrable (fun x => (f x) ^ 2) M :=
    integrable_bounded_real (hf.pow_const 2) (fun x => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfbound x) 2)
  rw [← integral_div]
  exact integral_mono ((he.sub (integrable_const 1)).sub hi) (hsq.div_const _)
    (fun x => exp_remainder_bound hb hb3 (hfbound x))

lemma poissonSum_neg {S : Type*} [MeasurableSpace S] (f : S → ℝ) (ν : Measure S) :
    poissonSum (fun x => -f x) ν = -poissonSum f ν := by
  simp only [poissonSum, neg_neg]
  ring

lemma poissonSum_nonneg_mul {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (hf : Measurable f) (ν : Measure S) {a : ℝ} (ha : 0 ≤ a) :
    poissonSum (fun x => a * f x) ν = a * poissonSum f ν := by
  have he : ∀ x, -(a * f x) = a * -f x := fun _ => by ring
  simp only [poissonSum, he, ENNReal.ofReal_mul ha]
  rw [lintegral_const_mul _ hf.ennreal_ofReal,
    lintegral_const_mul _ (show Measurable (fun x => ENNReal.ofReal (-f x)) from hf.neg.ennreal_ofReal)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha]
  ring

lemma poissonSum_mul {S : Type*} [MeasurableSpace S] {f : S → ℝ}
    (hf : Measurable f) (ν : Measure S) (a : ℝ) :
    poissonSum (fun x => a * f x) ν = a * poissonSum f ν := by
  by_cases ha : 0 ≤ a
  · exact poissonSum_nonneg_mul hf ν ha
  · have ha' : 0 ≤ -a := by linarith
    have he : (fun x => a * f x) = (fun x => -((-a) * f x)) := by funext x; ring
    rw [he, poissonSum_neg, poissonSum_nonneg_mul hf ν ha']
    ring

end CriticalFK.P31
