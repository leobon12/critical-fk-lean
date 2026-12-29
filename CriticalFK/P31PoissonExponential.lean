import CriticalFK.P31PoissonSum

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma poisson_exp_piece {S : Type*} [MeasurableSpace S] (p : Measure S)
    [IsProbabilityMeasure p] (r : ℝ≥0) {f : S → ℝ} (hf : Measurable f)
    (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂p ≠ ⊤) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (poissonSum f (MoT.POIA.piece ω)))
      ∂(poissonMeasure r).prod (Measure.infinitePi fun _ : ℕ => p)) =
      ENNReal.ofReal (Real.exp ((r : ℝ) *
        ((∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂p).toReal - 1))) := by
  have hg : Measurable fun x => ENNReal.ofReal (Real.exp (f x)) :=
    (Real.measurable_exp.comp hf).ennreal_ofReal
  have hG : Measurable fun ω => ENNReal.ofReal (Real.exp (poissonSum f (MoT.POIA.piece ω))) :=
    ((Real.measurable_exp.comp (measurable_poissonSum hf)).comp
      MoT.POIA.measurable_piece).ennreal_ofReal
  rw [lintegral_prod _ hG.aemeasurable]
  have he : ∀ k : ℕ,
      (∫⁻ x : ℕ → S, ENNReal.ofReal (Real.exp (poissonSum f (MoT.POIA.piece (k, x))))
        ∂Measure.infinitePi (fun _ : ℕ => p)) =
      (∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂p) ^ k := by
    intro k
    simp_rw [poissonSum_piece hf, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range k)
      (fun (j : ℕ) (x : ℕ → S) => ENNReal.ofReal (Real.exp (f (x j))))
      (iIndepFun_infinitePi (P := fun _ : ℕ => p)
        (X := fun _ x => ENNReal.ofReal (Real.exp (f x))) fun _ => hg)
      (fun j => hg.comp (measurable_pi_apply j))]
    have hi : ∀ j : ℕ,
        (∫⁻ x : ℕ → S, ENNReal.ofReal (Real.exp (f (x j)))
          ∂Measure.infinitePi (fun _ : ℕ => p)) =
        ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂p := fun j =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => p) j).lintegral_comp hg
    simp [hi]
  simp_rw [he]
  exact poisson_generating r hfin

/-- Exponential formula for an arbitrary real mark at finite activity. The
normalization is only in this intermediate lemma; later bounds use the original
intensity. Finite exponential moment of the mark is the exact condition needed. -/
theorem poisson_exp_finite {Ω : Type*} {S : Type} [MeasurableSpace Ω]
    [MeasurableSpace S] [Inhabited S] {P : Measure Ω} {M : Measure S}
    [IsFiniteMeasure M] {N : Ω → Measure S}
    (hN : MoT.Lev.IsPoisson N M P) (hm : Measurable N)
    {f : S → ℝ} (hf : Measurable f)
    (hfin : ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂MoT.prb M ≠ ⊤) :
    (∫⁻ ω, ENNReal.ofReal (Real.exp (poissonSum f (N ω))) ∂P) =
      ENNReal.ofReal (Real.exp ((M univ).toReal *
        ((∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂MoT.prb M).toReal - 1))) := by
  have hg := (Real.measurable_exp.comp (measurable_poissonSum hf)).ennreal_ofReal
  exact ((poisson_piece_law hN hm).comp hg).lintegral_eq.trans
    (poisson_exp_piece (MoT.prb M) (M univ).toNNReal hf hfin)

end CriticalFK.P31
