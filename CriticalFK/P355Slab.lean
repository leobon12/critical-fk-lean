import CriticalFK.P354Main

/-! P355: `S16.U8_9c`. The exact Gaussian formula is P354's; here the uniform bounds for finitely many recipes and the clipped input. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P355

theorem measurable_shift (f : ℂ → ℝ) : Measurable (S16.addCylinder f) := Lib.N25_2.measurable_add_fld _

section
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} {X : Ω → ℝ} {E : ℝ}

/-- Exponential moments of a Gaussian pairing. -/
theorem exp_moment (hE : 0 ≤ E) (hX : Measurable X) (h : Q.map X = gaussianReal 0 (Real.toNNReal E)) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * X ω)) Q ∧ ∫ ω, Real.exp (t * X ω) ∂Q = Real.exp (E * t ^ 2 / 2) := by
  have i1 : Integrable (fun x : ℝ => Real.exp (t * x)) (Q.map X) := by rw [h]; exact integrable_exp_mul_gaussianReal t
  refine ⟨i1.comp_measurable hX, ?_⟩
  have h1 := mgf_gaussianReal (X := X) (p := Q) ⟨hX.aemeasurable, h⟩ t
  rw [mgf, Real.coe_toNNReal _ hE] at h1
  rw [h1]; congr 1; ring

/-- The tail of the pairing, before and after the shift, with one bound for all energies up to `Emax`. -/
theorem tail_bounds [IsProbabilityMeasure Q] {Emax : ℝ} (hE : 0 ≤ E) (hEm : E ≤ Emax) (hX : Measurable X)
    (h : Q.map X = gaussianReal 0 (Real.toNNReal E)) (M : ℝ) :
    Q {ω | M < |X ω|} ≤ ENNReal.ofReal (2 * Real.exp (Emax / 2) * Real.exp (-M)) := by
  obtain ⟨i1, e1⟩ := exp_moment hE hX h 1
  obtain ⟨i2, e2⟩ := exp_moment hE hX h (-1)
  have hsub : {ω | M < |X ω|} ⊆ {ω | Real.exp M ≤ Real.exp (1 * X ω) + Real.exp (-1 * X ω)} := fun ω hω => by
    have hω' : M < |X ω| := hω
    change Real.exp M ≤ _
    rcases lt_abs.1 hω' with h1 | h1
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.2 (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
  refine (measure_mono hsub).trans ?_
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun ω => Real.exp (1 * X ω) + Real.exp (-1 * X ω))
    (ae_of_all _ fun ω => by positivity) (i1.add i2) (Real.exp M)
  rw [integral_add i1 i2, e1, e2] at hm
  rw [← ENNReal.ofReal_toReal (measure_ne_top Q _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 : Real.exp (E * 1 ^ 2 / 2) + Real.exp (E * (-1) ^ 2 / 2) ≤ 2 * Real.exp (Emax / 2) := by
    have : Real.exp (E / 2) ≤ Real.exp (Emax / 2) := Real.exp_le_exp.2 (by linarith)
    norm_num; linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos M), mul_comm]
  exact hm.trans h2

/-- The mass of a set for the shifted law, by Cauchy–Schwarz in the elementary form `D ≤ T + D²/T`. -/
theorem shifted_mass (hE : 0 ≤ E) (hX : Measurable X)
    (h : Q.map X = gaussianReal 0 (Real.toNNReal E)) {B : Set Ω} {T : ℝ} (hT : 0 < T) :
    Q.withDensity (fun ω => S16.gaussianLikelihood E (X ω)) B ≤ ENNReal.ofReal T * Q B + ENNReal.ofReal (Real.exp E / T) := by
  obtain ⟨i2, e2⟩ := exp_moment hE hX h 2
  have hp : ∀ ω, S16.gaussianLikelihood E (X ω) ≤ ENNReal.ofReal T + ENNReal.ofReal (Real.exp (2 * X ω) * (Real.exp (-E) / T)) := fun ω => by
    rw [← ENNReal.ofReal_add hT.le (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set D := Real.exp (X ω - E / 2) with hD
    have e : Real.exp (2 * X ω) * (Real.exp (-E) / T) = D ^ 2 / T := by
      rw [hD, ← mul_div_assoc, ← Real.exp_add, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rw [e]
    by_cases h1 : D ≤ T
    · have : 0 ≤ D ^ 2 / T := by positivity
      linarith
    · have h2 : D ≤ D ^ 2 / T := by
        rw [le_div_iff₀ hT, pow_two]; exact mul_le_mul_of_nonneg_left (not_le.1 h1).le (Real.exp_pos _).le
      linarith
  have m1 : Measurable fun ω => ENNReal.ofReal (Real.exp (2 * X ω) * (Real.exp (-E) / T)) :=
    ((Real.measurable_exp.comp (hX.const_mul 2)).mul_const _).ennreal_ofReal
  have h0 : ∫⁻ ω, ENNReal.ofReal (Real.exp (2 * X ω) * (Real.exp (-E) / T)) ∂Q = ENNReal.ofReal (Real.exp E / T) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (i2.mul_const _) (ae_of_all _ fun ω => by positivity), integral_mul_const, e2,
      ← mul_div_assoc, ← Real.exp_add]
    congr 3; ring
  have mL : Measurable fun ω => S16.gaussianLikelihood E (X ω) := (Real.measurable_exp.comp (hX.sub_const _)).ennreal_ofReal
  calc _ ≤ Q.withDensity (fun ω => S16.gaussianLikelihood E (X ω)) (toMeasurable Q B) := measure_mono (subset_toMeasurable _ _)
    _ = ∫⁻ ω in toMeasurable Q B, S16.gaussianLikelihood E (X ω) ∂Q := withDensity_apply _ (measurableSet_toMeasurable _ _)
    _ ≤ ∫⁻ ω in toMeasurable Q B, (ENNReal.ofReal T + ENNReal.ofReal (Real.exp (2 * X ω) * (Real.exp (-E) / T))) ∂Q :=
        lintegral_mono fun ω => hp ω
    _ = ENNReal.ofReal T * Q B + ∫⁻ ω in toMeasurable Q B, ENNReal.ofReal (Real.exp (2 * X ω) * (Real.exp (-E) / T)) ∂Q := by
        rw [lintegral_add_left measurable_const, setLIntegral_const, measure_toMeasurable]
    _ ≤ _ := by gcongr; exact (setLIntegral_le_lintegral _ _).trans h0.le

end

/-- The constants: first the cut `T` of the density, then the cut `M` of the pairings. -/
theorem choose_cuts (k : ℕ) (Emax : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ T M : ℝ, 0 < T ∧ 0 < M ∧
    (k : ℝ) * (2 * Real.exp (Emax / 2) * Real.exp (-M)) ≤ ε ∧
    T * ((k : ℝ) * (2 * Real.exp (Emax / 2) * Real.exp (-M))) + Real.exp Emax / T ≤ ε := by
  have hT : 0 < 2 * Real.exp Emax / ε := by positivity
  have h1 : Tendsto (fun M : ℝ => (k : ℝ) * (2 * Real.exp (Emax / 2) * Real.exp (-M))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (2 * Real.exp (Emax / 2))).const_mul (k : ℝ)
    simpa using this
  have h2 : Tendsto (fun M : ℝ => 2 * Real.exp Emax / ε * ((k : ℝ) * (2 * Real.exp (Emax / 2) * Real.exp (-M)))) atTop (𝓝 0) := by
    simpa using h1.const_mul (2 * Real.exp Emax / ε)
  obtain ⟨M, a1, a2, a3⟩ := ((h1.eventually (eventually_le_nhds hε)).and
    ((h2.eventually (eventually_le_nhds (half_pos hε))).and (eventually_gt_atTop 0))).exists
  refine ⟨_, M, hT, a3, a1, ?_⟩
  have e : Real.exp Emax / (2 * Real.exp Emax / ε) = ε / 2 := by field_simp
  rw [e]; linarith

theorem smooth_zero (U : Window) : S16.smoothInteriorShift U fun _ => 0 := by
  have e : tsupport (fun _ : ℂ => (0 : ℝ)) = ∅ := tsupport_eq_empty_iff.2 rfl
  refine ⟨contDiff_const, ?_, by rw [e]; exact empty_subset _⟩
  rw [HasCompactSupport, e]; exact isCompact_empty

theorem prob_sampler {m K : ℝ} (hm : 0 < m) {ends : Measure (ℝ × ℝ)} [IsProbabilityMeasure ends]
    (he : ∀ᵐ xy ∂ends, xy.1 < K ∧ xy.2 < K) : IsProbabilityMeasure (S16.slabSampler m K ends) :=
  (P354.SlabGaussianFormula_of m K ends _ hm he (smooth_zero _)).1

theorem ge_of_compl {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {A : Set Ω} (hA : MeasurableSet A)
    {ε : ℝ} (h0 : 0 ≤ ε) (h : Q Aᶜ ≤ ENNReal.ofReal ε) : ENNReal.ofReal (1 - ε) ≤ Q A := by
  rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, tsub_le_iff_right, ← prob_add_prob_compl (μ := Q) hA]
  gcongr

/-- **The uniform comparison for finitely many recipes.** -/
theorem quantitative : S16.QuantitativeSlabComparison := by
  intro k Emax ε h0 hε
  obtain ⟨T, M, hT, hM, a1, a2⟩ := choose_cuts k Emax hε
  refine ⟨Real.exp (M + Emax), Real.one_le_exp (by positivity), fun m K ends _ f hm he hf => ?_⟩
  intro Q
  have H := fun i => P354.SlabGaussianFormula_of m K ends (f i) hm he (hf i).1
  have hQ : IsProbabilityMeasure Q := prob_sampler hm he
  set B : Set S01.CylinderField := ⋃ i, {h | M < |S16.dirichletPairing (f i) h|} with hB
  have mB : MeasurableSet B := MeasurableSet.iUnion fun i => measurableSet_lt measurable_const (H i).2.2.1.abs
  have b0 : Q B ≤ ENNReal.ofReal ((k : ℝ) * (2 * Real.exp (Emax / 2) * Real.exp (-M))) := by
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      tail_bounds (H i).2.1 (hf i).2 (H i).2.2.1 (H i).2.2.2.1 M).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg k),
      ENNReal.ofReal_natCast]
  refine ⟨Bᶜ, mB.compl, ge_of_compl mB.compl hε.le ?_, fun i => ?_, fun h hh i => ?_⟩
  · rw [compl_compl]; exact b0.trans (ENNReal.ofReal_le_ofReal a1)
  · have hp : IsProbabilityMeasure (Q.map (S16.addCylinder (f i))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_shift _).aemeasurable).2 inferInstance
    refine ge_of_compl mB.compl hε.le ?_
    rw [compl_compl]
    have e : Q.map (S16.addCylinder (f i)) = _ := (H i).2.2.2.2.1
    rw [e]
    refine (shifted_mass (H i).2.1 (H i).2.2.1 (H i).2.2.2.1 hT).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal a2))
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hT.le]
    gcongr
    exact (hf i).2
  · have h1 : |S16.dirichletPairing (f i) h| ≤ M := not_lt.1 fun h2 => hh (mem_iUnion.2 ⟨i, h2⟩)
    obtain ⟨h2, h3⟩ := abs_le.1 h1
    have h4 := (H i).2.1
    have h5 := (hf i).2
    constructor
    · rw [← Real.exp_neg]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

/-- **U8.9c**, without hypotheses. -/
theorem U8_9c_of : S16.U8_9c := by
  refine ⟨P354.SlabGaussianFormula_of, quantitative, fun m K ends _ f A hm he hf _ => ?_⟩
  rw [← (P354.SlabGaussianFormula_of m K ends f hm he hf).2.2.2.2.1]
  exact Measure.map_mono Measure.restrict_le_self (measurable_shift f)

end CriticalFK.P355
#print axioms CriticalFK.P355.U8_9c_of
