import CriticalFK.F04SubordinateMarginal

/-! # Independence of the subordinated increments.

Condition first on the clock, factor Brownian increments, and then factor the
independent clock increments. Characteristic functions identify independence.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Subordination

lemma brownian_increment_product (n : ℕ) (t : Fin (n + 1) → ℝ≥0)
    (ht : Monotone t) (u : Fin n → ℝ) :
    ∫ w : BrownianPath, ∏ i, Complex.exp
      (((u i * (Real.sqrt 2 * (w (t i.succ) - w (t i.castSucc))) : ℝ) : ℂ) * Complex.I)
      ∂MoT.Lev.wiener =
      ∏ i, Complex.exp (-((u i ^ 2 * ((t i.succ : ℝ) - t i.castSucc) : ℝ) : ℂ)) := by
  have hi := MoT.S04L1.isPreBrownianReal_wiener.hasIndepIncrements n t ht
  have he := hi.integral_fun_prod_comp
    (f := fun i x => Complex.exp (((u i * (Real.sqrt 2 * x) : ℝ) : ℂ) * Complex.I))
    (fun i => ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)).aemeasurable)
    (fun _ => by fun_prop)
  rw [he]
  exact Finset.prod_congr rfl fun i _ => brownian_increment_char (ht (Fin.castSucc_le_succ i)) (u i)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : ℝ≥0 → Ω → ℝ≥0}

lemma clock_increment_product (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (u : Fin n → ℝ) :
    ∫ ω, ∏ i, Complex.exp (-((u i ^ 2 * ((T (t i.succ) ω : ℝ) - T (t i.castSucc) ω) : ℝ) : ℂ))
      ∂P = ∏ i, Complex.exp (-(((t i.succ - t i.castSucc : ℝ≥0) * |u i| : ℝ) : ℂ)) := by
  have hi := hT.stable.indep n t ht
  have he := hi.integral_fun_prod_comp
    (f := fun i x => Complex.exp (-((u i ^ 2 * x : ℝ) : ℂ)))
    (fun i => ((hT.meas _).subtype_val.sub (hT.meas _).subtype_val).aemeasurable)
    (fun _ => by fun_prop)
  rw [he]
  apply Finset.prod_congr rfl
  intro i _
  have he' : (fun ω => Complex.exp
      (-((u i ^ 2 * ((T (t i.succ) ω : ℝ) - T (t i.castSucc) ω) : ℝ) : ℂ))) =
      (fun ω => (Real.exp (-u i ^ 2 * ((T (t i.succ) ω : ℝ) - T (t i.castSucc) ω)) : ℂ)) := by
    funext ω
    simp [Complex.ofReal_exp]
  rw [he', integral_complex_ofReal,
    clock_increment_laplace hT (ht (Fin.castSucc_le_succ i)) (u i)]
  simp [Complex.ofReal_exp]

lemma run_increment_product (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T)
    (n : ℕ) (t : Fin (n + 1) → ℝ≥0) (ht : Monotone t) (u : Fin n → ℝ) :
    ∫ p, ∏ i, Complex.exp
      (((u i * (run T (t i.succ) p - run T (t i.castSucc) p) : ℝ) : ℂ) * Complex.I)
      ∂P.prod MoT.Lev.wiener =
      ∏ i, Complex.exp (-(((t i.succ - t i.castSucc : ℝ≥0) * |u i| : ℝ) : ℂ)) := by
  have hm : ∀ i : Fin n, Measurable (fun p => run T (t i.succ) p - run T (t i.castSucc) p) :=
    fun i => (measurable_run hT.meas _).sub (measurable_run hT.meas _)
  have hi : Integrable (fun p => ∏ i, Complex.exp
      (((u i * (run T (t i.succ) p - run T (t i.castSucc) p) : ℝ) : ℂ) * Complex.I))
      (P.prod MoT.Lev.wiener) := by
    refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun p => ?_)
    · exact (Finset.measurable_prod Finset.univ fun i _ => Complex.measurable_exp.comp
        ((Complex.measurable_ofReal.comp ((hm i).const_mul (u i))).mul_const
          Complex.I)).aestronglyMeasurable
    simp only [norm_prod, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one, le_refl]
  rw [integral_prod _ hi]
  have he : (fun ω => ∫ w : BrownianPath, ∏ i, Complex.exp
      (((u i * (run T (t i.succ) (ω, w) - run T (t i.castSucc) (ω, w)) : ℝ) : ℂ) *
        Complex.I) ∂MoT.Lev.wiener) =ᵐ[P]
      (fun ω => ∏ i, Complex.exp
        (-((u i ^ 2 * ((T (t i.succ) ω : ℝ) - T (t i.castSucc) ω) : ℝ) : ℂ))) := by
    filter_upwards [hT.stable.mono] with ω hω
    simp only [run, ← mul_sub]
    apply brownian_increment_product n (fun i => T (t i) ω)
    exact fun i j hij => by exact_mod_cast hω (ht hij)
  rw [integral_congr_ae he, clock_increment_product hT n t ht u]

theorem run_independent_increments (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) :
    HasIndepIncrements (run T) (P.prod MoT.Lev.wiener) := by
  intro n t ht
  have hm : ∀ i : Fin n, Measurable (fun p => run T (t i.succ) p - run T (t i.castSucc) p) :=
    fun i => (measurable_run hT.meas _).sub (measurable_run hT.meas _)
  have hm0 : ∀ t, Measurable (run T t) := measurable_run hT.meas
  rw [iIndepFun_iff_charFun_pi (fun i => (hm i).aemeasurable)]
  intro u
  simp_rw [(run_increment_law hT (ht (Fin.castSucc_le_succ _))).map_eq, cauchy_characteristic]
  rw [← run_increment_product hT n t ht (fun i => u i), charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  apply integral_congr_ae (.of_forall fun p => ?_)
  rw [← Complex.exp_sum]
  simp [PiLp.inner_apply, Finset.sum_mul]

theorem run_levy (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) :
    MoT.Lev.IsLevy (run T) (P.prod MoT.Lev.wiener) where
  meas t := (measurable_run hT.meas t).aemeasurable
  zero := by
    have h := run_law hT 0
    rw [cauchyMeasure_zero_scale] at h
    exact h.ae_eq_of_dirac
  indep := run_independent_increments hT
  stat s t hst := ⟨(run_increment_law hT hst).aemeasurable, (run_law hT (t - s)).aemeasurable,
    (run_increment_law hT hst).map_eq.trans (run_law hT (t - s)).map_eq.symm⟩
  cadlag := run_cadlag hT

lemma scaled_run_law (hT : MoT.Pf.S02_B3b.Sub (1 / 2) P T) (r t : ℝ≥0) :
    HasLaw (fun p => (r : ℝ) * run T t p) (cauchyMeasure 0 (r * t))
      (P.prod MoT.Lev.wiener) := by
  refine ⟨((measurable_run hT.meas t).const_mul (r : ℝ)).aemeasurable,
    Measure.ext_of_charFun (funext fun u => ?_)⟩
  rw [charFun_map_mul_comp (measurable_run hT.meas t).aemeasurable,
    (run_law hT t).map_eq, cauchy_characteristic, cauchy_characteristic]
  congr 2
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (r : ℝ) from r.property), NNReal.coe_mul]
  push_cast
  ring

#print axioms run_independent_increments
#print axioms run_levy
#print axioms scaled_run_law

end CriticalFK.F04.Subordination
