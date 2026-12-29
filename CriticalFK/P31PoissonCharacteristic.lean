import CriticalFK.P31PoissonSum

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poisson_complex_generating (r : ℝ≥0) (z : ℂ) :
    (∫ k : ℕ, z ^ k ∂poissonMeasure r) = Complex.exp ((r : ℂ) * (z - 1)) := by
  rw [integral_poissonMeasure]
  calc
    _ = ∑' k : ℕ, (Real.exp (-(r : ℝ)) : ℂ) * (((r : ℂ) * z) ^ k / k.factorial) := by
      congr 1
      funext k
      simp only [Complex.real_smul]
      push_cast
      rw [mul_pow]
      ring
    _ = (Real.exp (-(r : ℝ)) : ℂ) * ∑' k : ℕ, ((r : ℂ) * z) ^ k / k.factorial := tsum_mul_left
    _ = (Real.exp (-(r : ℝ)) : ℂ) * Complex.exp ((r : ℂ) * z) := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).tsum_eq,
        Complex.exp_eq_exp_ℂ]
    _ = _ := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      push_cast
      congr 1
      ring

lemma integrable_phase {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsFiniteMeasure P] {f : S → ℝ} (hf : Measurable f) :
    Integrable (fun x => Complex.exp ((f x : ℂ) * Complex.I)) P := by
  refine (integrable_const (1 : ℝ)).mono'
    ((Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp hf).mul_const _)).aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  simp only [Complex.norm_exp_ofReal_mul_I, le_refl]

lemma poisson_phase_piece {S : Type*} [MeasurableSpace S] (p : Measure S)
    [IsProbabilityMeasure p] (r : ℝ≥0) {f : S → ℝ} (hf : Measurable f) :
    (∫ ω, Complex.exp ((poissonSum f (MoT.POIA.piece ω) : ℂ) * Complex.I)
      ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => p)) =
      Complex.exp ((r : ℂ) * ((∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂p) - 1)) := by
  have hg : Measurable fun x => Complex.exp ((f x : ℂ) * Complex.I) := by fun_prop
  have hG : Integrable
      (fun ω => Complex.exp ((poissonSum f (MoT.POIA.piece ω) : ℂ) * Complex.I))
      ((poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => p)) :=
    integrable_phase ((measurable_poissonSum hf).comp MoT.POIA.measurable_piece)
  rw [integral_prod _ hG]
  have he : ∀ k : ℕ,
      (∫ x : ℕ → S, Complex.exp ((poissonSum f (MoT.POIA.piece (k, x)) : ℂ) * Complex.I)
        ∂Measure.infinitePi (fun _ : ℕ => p)) =
      (∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂p) ^ k := by
    intro k
    have hprod : ∀ x : ℕ → S,
        Complex.exp ((poissonSum f (MoT.POIA.piece (k, x)) : ℂ) * Complex.I) =
        ∏ j : Fin k, Complex.exp ((f (x j) : ℂ) * Complex.I) := by
      intro x
      rw [poissonSum_piece hf]
      push_cast
      rw [Finset.sum_mul, Complex.exp_sum]
      exact (Fin.prod_univ_eq_prod_range
        (fun j => Complex.exp ((f (x j) : ℂ) * Complex.I)) k).symm
    simp_rw [hprod]
    have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => p)
      (X := fun _ x => Complex.exp ((f x : ℂ) * Complex.I)) fun _ => hg).precomp
        (Fin.val_injective (n := k))
    rw [hi.integral_fun_prod_eq_prod_integral
      (fun j => (hg.comp (measurable_pi_apply (j : ℕ))).aestronglyMeasurable)]
    have hj : ∀ j : Fin k,
        (∫ x : ℕ → S, Complex.exp ((f (x j) : ℂ) * Complex.I)
          ∂Measure.infinitePi (fun _ : ℕ => p)) =
        ∫ x, Complex.exp ((f x : ℂ) * Complex.I) ∂p := by
      intro j
      have hp := measurePreserving_eval_infinitePi (fun _ : ℕ => p) (j : ℕ)
      exact (integral_map hp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
        (by rw [hp.map_eq])
    simp [hj]
  simp_rw [he]
  exact poisson_complex_generating r _

theorem poisson_characteristic_finite {Ω : Type*} {S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [Inhabited S] {P : Measure Ω} {M : Measure S}
    [IsFiniteMeasure M] {N : Ω → Measure S}
    (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N)
    {f : S → ℝ} (hf : Measurable f) :
    (∫ ω, Complex.exp ((poissonSum f (N ω) : ℂ) * Complex.I) ∂P) =
      Complex.exp (∫ x, (Complex.exp ((f x : ℂ) * Complex.I) - 1) ∂M) := by
  have hg : Measurable fun ν : Measure S =>
      Complex.exp ((poissonSum f ν : ℂ) * Complex.I) := by
    exact Complex.measurable_exp.comp
      ((Complex.measurable_ofReal.comp (measurable_poissonSum hf)).mul_const _)
  refine (((poisson_piece_law hN hm).comp hg).integral_eq.trans
    (poisson_phase_piece _ _ hf)).trans ?_
  congr 1
  conv_rhs => rw [← MoT.S04J0.smul_prb M, integral_smul_measure,
    integral_sub (integrable_phase hf) (integrable_const (1 : ℂ))]
  simp [Complex.real_smul, ENNReal.toReal]

end CriticalFK.P31
