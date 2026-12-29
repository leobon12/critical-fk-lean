import CriticalFK.P35Drift

/-! P35: two measures on the path space, perhaps infinite, agree when the test functions have the same finite integrals. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P35
open MoT MoT.S04L1 MoT.Pf.S24_N7

/-- The continuous cutoff `min 1 (X 0 + n)⁺`. -/
def ramp (n : ℕ) (X : C(ℝ, ℝ)) : ℝ≥0 := min 1 (X 0 + n).toNNReal

theorem continuous_ramp (n : ℕ) : Continuous (ramp n) :=
  continuous_const.min (continuous_real_toNNReal.comp ((continuous_eval_const (0 : ℝ)).add continuous_const))

theorem ramp_mono (X : C(ℝ, ℝ)) : Monotone fun n => ramp n X := fun m n h =>
  min_le_min le_rfl (Real.toNNReal_le_toNNReal (by have : (m : ℝ) ≤ n := by exact_mod_cast h
                                                   linarith))

theorem ramp_sup (X : C(ℝ, ℝ)) : ⨆ n, (ramp n X : ℝ≥0∞) = 1 := by
  refine le_antisymm (iSup_le fun n => by exact_mod_cast min_le_left _ _) ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (1 - X 0)
  refine le_trans ?_ (le_iSup _ n)
  have : ramp n X = 1 := min_eq_left (by
    rw [← Real.toNNReal_one]; exact Real.toNNReal_le_toNNReal (by linarith))
  rw [this]; simp

/-- The test functions made from the cutoff and finitely many values. -/
theorem isTest_ramp (n : ℕ) (I : Finset ℝ) (g : (I → ℝ) →ᵇ ℝ≥0) :
    ∃ (S : ℝ≥0) (L : ℝ) (C : ℝ≥0), IsTest (fun X => ramp n X * g fun i => X i) S L C := by
  refine ⟨∑ i ∈ I, ‖i‖₊, n, nndist g 0, ⟨?_, ?_, ?_, ?_⟩⟩
  · exact (continuous_ramp n).mul (g.continuous.comp (continuous_pi fun i => continuous_eval_const (i : ℝ)))
  · intro X
    refine (mul_le_of_le_one_left zero_le (min_le_left _ _)).trans ?_
    exact BoundedContinuousFunction.NNReal.upper_bound g _
  · intro X hX
    have : ramp n X = 0 := by
      rw [ramp, Real.toNNReal_of_nonpos (by linarith)]; simp
    rw [this, zero_mul]
  · intro X Y h
    have hI : ∀ i ∈ I, X i = Y i := fun i hi => h i (by
      have h1 : ‖i‖₊ ≤ ∑ i ∈ I, ‖i‖₊ := Finset.single_le_sum (f := fun i : ℝ => ‖i‖₊) (fun _ _ => zero_le) hi
      have h2 : ((‖i‖₊ : ℝ≥0) : ℝ) ≤ ((∑ i ∈ I, ‖i‖₊ : ℝ≥0) : ℝ) := NNReal.coe_le_coe.2 h1
      rwa [coe_nnnorm, Real.norm_eq_abs] at h2)
    have h0 : X 0 = Y 0 := h 0 (by rw [abs_zero]; exact NNReal.coe_nonneg _)
    have e : (fun i : I => X i) = fun i : I => Y i := funext fun i => hI i i.2
    simp only [ramp, h0, e]

theorem ext_of_test {μ ν : Measure C(ℝ, ℝ)}
    (h : ∀ (G : C(ℝ, ℝ) → ℝ≥0) (S : ℝ≥0) (L : ℝ) (C : ℝ≥0), IsTest G S L C → ∫⁻ X, G X ∂μ = ∫⁻ X, G X ∂ν)
    (hf : ∀ (G : C(ℝ, ℝ) → ℝ≥0) (S : ℝ≥0) (L : ℝ) (C : ℝ≥0), IsTest G S L C → ∫⁻ X, G X ∂μ ≠ ∞) : μ = ν := by
  have hrm (n : ℕ) : Measurable fun X => (ramp n X : ℝ≥0∞) := (continuous_ramp n).measurable.coe_nnreal_ennreal
  have hfin (n : ℕ) : ∫⁻ X, ramp n X ∂μ ≠ ∞ := by
    obtain ⟨S, L, C, hG⟩ := isTest_ramp n ∅ 1
    have := hf _ S L C hG
    simpa using this
  have heq (n : ℕ) : ∫⁻ X, ramp n X ∂μ = ∫⁻ X, ramp n X ∂ν := by
    obtain ⟨S, L, C, hG⟩ := isTest_ramp n ∅ 1
    have := h _ S L C hG
    simpa using this
  have key (n : ℕ) : μ.withDensity (fun X => ramp n X) = ν.withDensity (fun X => ramp n X) := by
    have f1 : IsFiniteMeasure (μ.withDensity fun X => (ramp n X : ℝ≥0∞)) := isFiniteMeasure_withDensity (hfin n)
    have f2 : IsFiniteMeasure (ν.withDensity fun X => (ramp n X : ℝ≥0∞)) := isFiniteMeasure_withDensity (heq n ▸ hfin n)
    have hc : Measurable fun f : C(ℝ, ℝ) => (f : ℝ → ℝ) :=
      measurable_pi_iff.2 fun x => (continuous_eval_const x).measurable
    refine ext_coe ?_
    have fin (I : Finset ℝ) : ((μ.withDensity fun X => (ramp n X : ℝ≥0∞)).map fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)).map I.restrict =
        ((ν.withDensity fun X => (ramp n X : ℝ≥0∞)).map fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)).map I.restrict := by
      refine ext_of_forall_lintegral_eq_of_IsFiniteMeasure fun g => ?_
      obtain ⟨S, L, C, hG⟩ := isTest_ramp n I g
      have hg : Measurable fun x : I → ℝ => (g x : ℝ≥0∞) := g.continuous.measurable.coe_nnreal_ennreal
      have hIm : Measurable (I.restrict : (ℝ → ℝ) → I → ℝ) := Finset.measurable_restrict I
      have hgm : Measurable fun X : C(ℝ, ℝ) => (g (I.restrict (X : ℝ → ℝ)) : ℝ≥0∞) := hg.comp (hIm.comp hc)
      have e (ρ : Measure C(ℝ, ℝ)) : ∫⁻ x, g x ∂((ρ.withDensity fun X => (ramp n X : ℝ≥0∞)).map
          fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)).map I.restrict = ∫⁻ X, ((ramp n X * g fun i => X i : ℝ≥0) : ℝ≥0∞) ∂ρ := by
        rw [Measure.map_map hIm hc, lintegral_map hg (hIm.comp hc)]
        change ∫⁻ X, (g (I.restrict (X : ℝ → ℝ)) : ℝ≥0∞) ∂ρ.withDensity _ = _
        rw [lintegral_withDensity_eq_lintegral_mul _ (hrm n) hgm]
        refine lintegral_congr fun X => ?_
        rw [ENNReal.coe_mul]; rfl
      rw [e μ, e ν]
      exact h _ S L C hG
    have g1 : IsFiniteMeasure ((μ.withDensity fun X => (ramp n X : ℝ≥0∞)).map fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)) :=
      Measure.isFiniteMeasure_map _ _
    have g2 (I : Finset ℝ) : IsFiniteMeasure (((ν.withDensity fun X => (ramp n X : ℝ≥0∞)).map
      fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)).map I.restrict) := Measure.isFiniteMeasure_map _ _
    exact IsProjectiveLimit.unique (P := fun I => ((ν.withDensity fun X => (ramp n X : ℝ≥0∞)).map
      fun f : C(ℝ, ℝ) => (f : ℝ → ℝ)).map I.restrict) (fun I => fin I) (fun I => rfl)
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have e (ρ : Measure C(ℝ, ℝ)) : ∫⁻ X, F X ∂ρ = ⨆ n, ∫⁻ X, F X ∂ρ.withDensity fun X => (ramp n X : ℝ≥0∞) := by
    have e1 (n : ℕ) : ∫⁻ X, F X ∂ρ.withDensity (fun X => (ramp n X : ℝ≥0∞)) = ∫⁻ X, ramp n X * F X ∂ρ :=
      lintegral_withDensity_eq_lintegral_mul _ (hrm n) hF
    simp only [e1]
    have e2 := lintegral_iSup (μ := ρ) (f := fun n X => (ramp n X : ℝ≥0∞) * F X) (fun n => (hrm n).mul hF)
      (fun m n hmn X => by
        have h1 : (ramp m X : ℝ≥0∞) ≤ ramp n X := ENNReal.coe_le_coe.2 (ramp_mono X hmn)
        exact mul_le_mul' h1 le_rfl)
    rw [← e2]
    refine lintegral_congr fun X => ?_
    rw [← ENNReal.iSup_mul, ramp_sup, one_mul]
  rw [e μ, e ν]
  simp only [key]

end CriticalFK.P35
