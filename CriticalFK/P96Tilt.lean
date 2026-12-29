import CriticalFK.P96Pivot

/-! P96. Gaussian tail of block suprema, also under the endpoint tilt. The tilt is split at a pivot
circle which encloses the block: the outer increment is independent of the block, the inner one has
bounded variance, so Cauchy–Schwarz loses only a constant. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric LQGMetric.CircleAvg DFGPS

namespace CriticalFK.P96
open CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- Gaussian tail of the block supremum, for all thresholds. -/
theorem blockSup_gauss (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) (R : NNReal) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ρ : ℝ, 0 < ρ → ∀ w : ℂ, ∀ u : ℝ, 0 ≤ u →
      P {ω | u ≤ blockSup H ρ w R ω} ≤ ENNReal.ofReal (C * Real.exp (-c * u ^ 2)) := by
  have := hh.gaussian.isProbabilityMeasure
  have hV : 0 < Real.sqrt (16 + 4 * R) ^ 2 := by positivity
  set σ := Real.sqrt (16 + 4 * R)
  refine ⟨2 * Real.exp (blkM R ^ 2 / (2 * σ ^ 2)), (2 * (2 * σ ^ 2))⁻¹, by positivity,
    by positivity, fun ρ hρ w u hu => ?_⟩
  obtain ⟨i1, e1⟩ := circleBlock_esup hh hH hρ w R 1 (Or.inl rfl)
  obtain ⟨i2, e2⟩ := circleBlock_esup hh hH hρ w R (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at i1 e1 i2 e2
  have ht := SupTail.tail_iSup_abs_le_gaussian (circleBlock_gaussian hh hH hρ w R)
    (circleBlock_centered hh hH hρ w) (circleBlock_cont hH hρ w R)
    i1 i2 e1 e2 (circleBlock_variance hh hH hρ w) hu
  rw [← ofReal_measureReal (measure_ne_top _ _)]
  refine ENNReal.ofReal_le_ofReal (ht.trans (le_of_eq ?_))
  congr 2
  rw [div_eq_mul_inv]; ring

lemma setLIntegral_cs {E : Set Ω} (hE : MeasurableSet E) {g : Ω → ℝ≥0∞} (hg : AEMeasurable g P) :
    ∫⁻ ω in E, g ω ∂P ≤ P E ^ (1 / 2 : ℝ) * (∫⁻ ω, g ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq P (Real.HolderConjugate.two_two)
    ((measurable_one.indicator hE).aemeasurable (μ := P)) hg
  have e1 : ∫⁻ ω, (E.indicator (1 : Ω → ℝ≥0∞) * g) ω ∂P = ∫⁻ ω in E, g ω ∂P := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  have e2 : ∫⁻ ω, E.indicator (1 : Ω → ℝ≥0∞) ω ^ (2 : ℝ) ∂P = P E := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [e1, e2] at h1
  exact h1

/-- the normalized exponential weight of a Gaussian variable of variance `v`, multiplied by `√2` -/
def ew (X : Ω → ℝ) (v : ℝ) (ω : Ω) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (√2 * X ω - v))

lemma sq2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)

lemma lintegral_ew {X : Ω → ℝ} (hX : AEMeasurable X P) {v : ℝ≥0}
    (hl : P.map X = gaussianReal 0 v) : ∫⁻ ω, ew X v ω ∂P = 1 := by
  have e : ∀ ω, ew X v ω = ENNReal.ofReal (Real.exp (-(v : ℝ))) *
      ENNReal.ofReal (Real.exp (√2 * X ω)) := fun ω => by
    rw [ew, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_gauss hX hl,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sq2]
  rw [show -(v : ℝ) + v * 2 / 2 = 0 by ring, Real.exp_zero, ENNReal.ofReal_one]

lemma setLIntegral_ew {X : Ω → ℝ} (hX : AEMeasurable X P) {v : ℝ≥0}
    (hl : P.map X = gaussianReal 0 v) {E : Set Ω} (hE : MeasurableSet E) :
    ∫⁻ ω in E, ew X v ω ∂P ≤ P E ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.exp v) := by
  have hm : AEMeasurable (ew X v) P := by unfold ew; fun_prop
  refine (setLIntegral_cs hE hm).trans (mul_le_mul_right (le_of_eq ?_) _)
  have e : ∀ ω, ew X v ω ^ (2 : ℝ) = ENNReal.ofReal (Real.exp (-(2 * v : ℝ))) *
      ENNReal.ofReal (Real.exp ((2 * √2) * X ω)) := fun ω => by
    rw [ew, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring
  simp only [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_exp_gauss hX hl,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_pow, sq2]
  congr 2; ring

/-- **The tilted block.** `N = H_r(x) - H_4(0)`. -/
theorem tilted_block (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) (R : NNReal) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : ℂ, ‖x‖ ≤ 1 → ∀ u : ℝ,
      MeasurableSet {ω | u ≤ blockSup H r x R ω} →
      ∫⁻ ω in {ω | u ≤ blockSup H r x R ω},
        ew (fun ω => H r x ω - H 4 0 ω) (Var[fun ω => H r x ω - H 4 0 ω; P]) ω ∂P ≤
        P {ω | u ≤ blockSup H r x R ω} ^ (1 / 2 : ℝ) * ENNReal.ofReal D := by
  have := hh.gaussian.isProbabilityMeasure
  have hR : (0 : ℝ) ≤ R := R.2
  set K : ℝ := 4 + R with hK
  have h4 : (0 : ℝ) < 4 := by norm_num
  refine ⟨Real.exp (10 * K), Real.exp_pos _, fun r hr hr1 x hx u hEm => ?_⟩
  set E := {ω | u ≤ blockSup H r x R ω}
  obtain ⟨hNm, hNl, hNv⟩ := inc_law hh hH hr h4 x 0
  have hN0 : 0 ≤ incCov x r 0 4 x r 0 4 := hNv ▸ variance_nonneg _ _
  by_cases hs : K * r ≤ 1
  · -- the block fits into the circle of radius `K r ≤ 1`
    have hsp : 0 < K * r := by positivity
    obtain ⟨hXm, hXl, hXv⟩ := inc_law hh hH hr hsp x x
    obtain ⟨hYm, hYl, hYv⟩ := inc_law hh hH hsp h4 x 0
    have hX0 : 0 ≤ incCov x r x (K * r) x r x (K * r) := hXv ▸ variance_nonneg _ _
    have hY0 : 0 ≤ incCov x (K * r) 0 4 x (K * r) 0 4 := hYv ▸ variance_nonneg _ _
    have hi := inner_outer_indep hh hH x hsp (by linarith : ‖x‖ + K * r ≤ 4)
    set X := fun ω => H r x ω - H (K * r) x ω
    set Y := fun ω => H (K * r) x ω - H 4 0 ω
    have hS := blockSup_inner hH hr x R (s := K * r) (by nlinarith) (by nlinarith)
    have hEi : @MeasurableSet Ω (MeasurableSpace.comap (innerProc H x (K * r)) inferInstance) E :=
      hS measurableSet_Ici
    have hXi : @Measurable Ω ℝ (MeasurableSpace.comap (innerProc H x (K * r)) inferInstance) _ X :=
      measurable_inner H x (K * r) ⟨(r, x), hr, by simp; nlinarith⟩
    have hXY : cov[X, Y; P] = 0 := by
      have hi2 : IndepFun X Y P := by
        rw [IndepFun_iff_Indep] at hi ⊢
        exact indep_of_indep_of_le_left hi hXi.comap_le
      exact hi2.covariance_eq_zero (gaussianReal_facts hXm hXl).2 (gaussianReal_facts hYm hYl).2
    have hsum : Var[fun ω => H r x ω - H 4 0 ω; P] =
        incCov x r x (K * r) x r x (K * r) + incCov x (K * r) 0 4 x (K * r) 0 4 := by
      have e : (fun ω => H r x ω - H 4 0 ω) = X + Y := by
        funext ω; simp only [X, Y, Pi.add_apply]; ring
      rw [e, variance_add (gaussianReal_facts hXm hXl).2 (gaussianReal_facts hYm hYl).2, hXY,
        hXv, hYv]
      ring
    set vX := incCov x r x (K * r) x r x (K * r)
    set vY := incCov x (K * r) 0 4 x (K * r) 0 4
    have hvX : vX ≤ 10 * K := by
      refine (incCov_self_le hr hsp x x).trans ?_
      have hrK : r ≤ K * r := by nlinarith
      rw [min_eq_left hrK, sub_self, norm_zero, add_zero, abs_of_nonpos (by linarith),
        neg_sub, ← sub_one_mul, mul_div_cancel_right₀ _ hr.ne']
      linarith
    have hf1 : @Measurable Ω ℝ≥0∞ (MeasurableSpace.comap (innerProc H x (K * r)) inferInstance) _
        (E.indicator (ew X vX)) := by
      let _ : MeasurableSpace Ω := MeasurableSpace.comap (innerProc H x (K * r)) inferInstance
      have : Measurable (ew X vX) := by unfold ew; fun_prop
      exact this.indicator hEi
    have hind : IndepFun (E.indicator (ew X vX)) (ew Y vY) P := by
      have hi3 : IndepFun (E.indicator (ew X vX)) Y P := by
        rw [IndepFun_iff_Indep] at hi ⊢
        exact indep_of_indep_of_le_left hi hf1.comap_le
      exact hi3.comp measurable_id
        (show Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (√2 * y - vY)) by fun_prop)
    have hXe : AEMeasurable (E.indicator (ew X vX)) P := by
      have : AEMeasurable (ew X vX) P := by unfold ew; fun_prop
      exact this.indicator hEm
    have hYe : AEMeasurable (ew Y vY) P := by unfold ew; fun_prop
    rw [hsum]
    calc _ = ∫⁻ ω, E.indicator (ew X vX) ω * ew Y vY ω ∂P := by
          rw [← lintegral_indicator hEm]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ E
          · rw [indicator_of_mem hω, indicator_of_mem hω]
            simp only [ew, X, Y]
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
          · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
      _ = (∫⁻ ω in E, ew X vX ω ∂P) * ∫⁻ ω, ew Y vY ω ∂P := by
          rw [← lintegral_indicator hEm]
          exact lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hXe hYe hind
      _ ≤ P E ^ (1 / 2 : ℝ) * ENNReal.ofReal (Real.exp vX) := by
          have a1 := lintegral_ew hYm hYl
          have a2 := setLIntegral_ew hXm hXl hEm
          rw [Real.coe_toNNReal _ hY0] at a1
          rw [Real.coe_toNNReal _ hX0] at a2
          rw [a1, mul_one]
          exact a2
      _ ≤ _ := by gcongr
  · -- large radii: the whole variance is bounded
    push Not at hs
    have a2 := setLIntegral_ew hNm hNl hEm
    rw [Real.coe_toNNReal _ hN0] at a2
    rw [hNv]
    refine a2.trans ?_
    have hv : incCov x r 0 4 x r 0 4 ≤ 10 * K := by
      refine (incCov_self_le hr h4 x 0).trans ?_
      rw [min_eq_left (by linarith), sub_zero, abs_of_nonpos (by linarith)]
      have : (-(r - 4) + ‖x‖) / r ≤ 5 * K := by
        rw [div_le_iff₀ hr]; nlinarith
      linarith
    gcongr

end CriticalFK.P96
