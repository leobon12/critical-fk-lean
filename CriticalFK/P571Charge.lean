import CriticalFK.P571Weak
import CriticalFK.P327Tight
import CriticalFK.S15DefsCharts

/-! P571: small-energy flows with density budgets. The mean charge of a flow is bounded, the numbers of
advances of a fixed size are bounded, and the arclength of a weak limit is at most C times the root of the area. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- All facts on the flows of one sample. Everything here is proved for the actual flows in P571Actual. -/
structure FlowData (A : Measure X) (ψ : ℕ → C(X, ℂ)) (D : ℕ → Set X) (b : ℕ → ℝ)
    (P : ℕ → Measure (Curve X)) (c C a : ℝ) : Prop where
  b_pos : ∀ n, 0 < b n
  c_pos : 0 < c
  C_pos : 0 < C
  a_pos : 0 < a
  prob : ∀ n, IsProbabilityMeasure (P n)
  paths : ∀ n, ∀ᵐ γ : Curve X ∂P n, range γ ⊆ D n ∧ range ((ψ n).comp γ) ⊆ Metric.closedBall 10 3 ∧
    1 ≤ dist (ψ n (γ ⟨0, by norm_num⟩)) (ψ n (γ ⟨1, by norm_num⟩))
  flow : ∀ n, ∃ σ, IsTrafficDensity A (P n) σ ∧ energy A σ ≤ ENNReal.ofReal (4 * b n)
  budget : ∀ U : Set ℂ, IsOpen U → closure U ⊆ Metric.ball 10 5 →
    DensityBudgetOn (fun _ => A) ψ D b U c C a

theorem mean_charge {A : Measure X} {P : Measure (Curve X)} {σ g : X → ℝ≥0∞} {b C : ℝ} {V : ℝ≥0∞}
    (hσ : IsTrafficDensity A P σ) (hE : energy A σ ≤ ENNReal.ofReal (4 * b))
    (hg : Measurable g) (hG : ENNReal.ofReal b * energy A g ≤ ENNReal.ofReal C * V) :
    ∫⁻ γ, lineIntegral g γ ∂P ≤ (ENNReal.ofReal (4 * C) * V) ^ (1 / 2 : ℝ) := by
  have h1 : ∫⁻ γ, lineIntegral g γ ∂P = ∫⁻ x, g x * σ x ∂A := by
    calc _ = ∫⁻ x, g x ∂traffic P :=
          (Measure.lintegral_bind (aemeasurable_arcMeasure P hσ.2.1) hg.aemeasurable).symm
      _ = _ := by
        rw [hσ.2.2, lintegral_withDensity_eq_lintegral_mul _ hσ.1 hg]
        exact lintegral_congr fun x => mul_comm _ _
  have h2 : (∫⁻ x, g x * σ x ∂A) ^ 2 ≤ ENNReal.ofReal (4 * C) * V := by
    refine (cauchy_schwarz A hg hσ.1).trans ?_
    calc _ ≤ energy A g * ENNReal.ofReal (4 * b) := by gcongr
      _ = 4 * (ENNReal.ofReal b * energy A g) := by
        rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring
      _ ≤ 4 * (ENNReal.ofReal C * V) := by gcongr
      _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num; ring
  rw [h1, ← ENNReal.rpow_le_rpow_iff (z := 2) (by norm_num), ← ENNReal.rpow_mul]
  simpa using h2

/-- A density which charges the pieces of a curve inside `U` charges the whole curve by the dyadic advances. -/
theorem step_charge {ψ : C(X, ℂ)} {D : Set X} {U : Set ℂ} {g : X → ℝ≥0∞} {c e : ℝ} (hc : 0 < c)
    (hg : ∀ γ : Curve X, range γ ⊆ D → range (ψ ∘ γ) ⊆ U →
      ENNReal.ofReal (c * projectedDiameter ψ γ - e) ≤ lineIntegral g γ)
    {γ : Curve X} (hγ : range γ ⊆ D) (m : ℕ) :
    ENNReal.ofReal c * step m U (retimedPath (ψ.comp γ)) ≤
      lineIntegral g γ + 2 ^ m * ENNReal.ofReal e := by
  classical
  obtain ⟨f, hf, -, -, he⟩ := P328.retime_spec (ψ.comp γ)
  let f' : C(Time, Time) := ⟨f, f.continuous⟩
  let η : Curve X := γ.comp f'
  have hη : arcMeasure η = arcMeasure γ := arcMeasure_comp_eq γ f' f.surjective (Or.inl hf.monotone)
  have e1 : retimedPath (ψ.comp γ) = ψ.comp η := by rw [he]; rfl
  rw [e1, step, Finset.mul_sum]
  have hterm : ∀ l ∈ Finset.range (2 ^ m), ENNReal.ofReal c *
      {β : Curve ℂ | MapsTo β (ccell m l) U}.indicator
        (fun β => edist (β (grid m l)) (β (grid m (l + 1)))) (ψ.comp η) ≤
      lineIntegral g (η.comp (sub m l)) + ENNReal.ofReal e := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    by_cases h : ψ.comp η ∈ {β : Curve ℂ | MapsTo β (ccell m l) U}
    · rw [indicator_of_mem h]
      have h1 := hg (η.comp (sub m l)) (by
        rintro _ ⟨t, rfl⟩; exact hγ ⟨f (sub m l t), rfl⟩) (by
        rintro _ ⟨t, rfl⟩; exact h (sub_mem hl' t))
      have h2 : dist (ψ.comp η (grid m l)) (ψ.comp η (grid m (l + 1))) ≤
          projectedDiameter ψ (η.comp (sub m l)) := by
        refine Metric.dist_le_diam_of_mem
          (isCompact_range (ψ.comp (η.comp (sub m l))).continuous).isBounded ?_ ?_
        · exact ⟨⟨0, by norm_num⟩, congrArg (fun t => ψ (η t)) (sub_zero' hl')⟩
        · exact ⟨⟨1, by norm_num⟩, congrArg (fun t => ψ (η t)) (sub_one' hl')⟩
      calc _ = ENNReal.ofReal (c * dist (ψ.comp η (grid m l)) (ψ.comp η (grid m (l + 1)))) := by
            rw [ENNReal.ofReal_mul hc.le, edist_dist]
        _ ≤ ENNReal.ofReal ((c * projectedDiameter ψ (η.comp (sub m l)) - e) + e) :=
            ENNReal.ofReal_le_ofReal (by nlinarith)
        _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add h1 le_rfl)
    · rw [indicator_of_notMem h, mul_zero]; exact zero_le
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ((sum_lineIntegral_sub_le η m).trans (le_of_eq ?_)) (le_of_eq ?_)
  · rw [lineIntegral, hη]; rfl
  · simp

omit [MeasurableSpace X] [BorelSpace X] in
theorem comp_measurable (ψ : C(X, ℂ)) : Measurable fun γ : Curve X => ψ.comp γ :=
  ψ.continuous_postcomp.measurable

variable {A : Measure X} {ψ : ℕ → C(X, ℂ)} {D : ℕ → Set X} {b : ℕ → ℝ}
  {P : ℕ → Measure (Curve X)} {c C a : ℝ}

/-- The errors of the budgets tend to zero. -/
theorem err_tendsto (h : 0 < a) (C : ℝ) :
    Tendsto (fun N : ℕ => C * Real.exp (-a * N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ => -a * (N : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by linarith)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C

theorem flowIn (h : FlowData A ψ D b P c C a) (n : ℕ) :
    FlowIn ((P n).map fun γ => (ψ n).comp γ) (Metric.closedBall 10 3) 1 := by
  have := h.prob n
  have hm := comp_measurable (ψ n)
  have hp := (Measure.isProbabilityMeasure_map_iff (μ := P n) hm.aemeasurable).2 (h.prob n)
  refine ⟨hp, ?_⟩
  rw [Measure.map_apply hm (P327.closed_flow_set Metric.isClosed_closedBall 1).measurableSet]
  refine (mem_ae_iff_prob_eq_one (hm (P327.closed_flow_set Metric.isClosed_closedBall 1).measurableSet)).1 ?_
  filter_upwards [h.paths n] with γ hγ using hγ.2

theorem exit_bound (h : FlowData A ψ D b P c C a) (s : ℝ) (hs : 0 < s) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ᶠ n in atTop,
      ∫⁻ β, exitCount β s ∂((P n).map fun γ => (ψ n).comp γ) ≤ K := by
  have hcl : closure (Metric.ball (10 : ℂ) 4) ⊆ Metric.ball 10 5 :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by norm_num))
  have hN := h.budget _ Metric.isOpen_ball hcl
  have he := (err_tendsto h.a_pos C).eventually (gt_mem_nhds (show (0 : ℝ) < c * s / 2 by
    have := h.c_pos; positivity))
  obtain ⟨N, ⟨g, hg⟩, hN2⟩ := (hN.and he).exists
  have hcs : 0 < c * s / 2 := by have := h.c_pos; positivity
  set V := volume (enlargement (Metric.ball (10 : ℂ) 4) (C * Real.exp (-a * N)))
  have hV : V < ∞ := by
    refine (measure_mono (t := Metric.ball (10 : ℂ) (4 + C * Real.exp (-a * N))) ?_).trans_lt
      measure_ball_lt_top
    intro z hz
    simp only [enlargement, mem_iUnion] at hz
    obtain ⟨y, hy, hz⟩ := hz
    rw [Metric.mem_ball] at hy hz ⊢
    linarith [dist_triangle z y 10]
  refine ⟨(ENNReal.ofReal (c * s / 2))⁻¹ * (ENNReal.ofReal (4 * C) * V) ^ (1 / 2 : ℝ), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 hcs))
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV).ne)
  filter_upwards [hg] with n hn
  obtain ⟨σ, hσ, hE⟩ := h.flow n
  have hm := mean_charge hσ hE hn.1 hn.2.2.1
  refine (lintegral_map_le _ (comp_measurable (ψ n)).aemeasurable).trans ?_
  calc ∫⁻ γ, exitCount ((ψ n).comp γ) s ∂P n ≤
      ∫⁻ γ, (ENNReal.ofReal (c * s / 2))⁻¹ * lineIntegral (g n) γ ∂P n := by
        refine lintegral_mono_ae ?_
        filter_upwards [h.paths n] with γ hγ
        have hb := (hn.2.2.2 γ hγ.1 (hγ.2.1.trans (Metric.closedBall_subset_ball (by norm_num)))).2
        refine iSup_le fun k => iSup_le fun t => iSup_le fun ht => iSup_le fun hd => ?_
        have h1 := hb k t ht
        rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le
          (Or.inl (ENNReal.ofReal_pos.2 hcs).ne') (Or.inl ENNReal.ofReal_ne_top)]
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : (k : ℝ) * s ≤ partitionAdvance ((ψ n).comp γ) k t := by
          have := Finset.sum_le_sum (s := Finset.univ) fun i (_ : i ∈ Finset.univ) => hd i
          simpa [partitionAdvance] using this
        have h3 := mul_le_mul_of_nonneg_left h2 h.c_pos.le
        have h4 := mul_le_mul_of_nonneg_right hN2.le (Nat.cast_nonneg (α := ℝ) k)
        linarith
    _ = (ENNReal.ofReal (c * s / 2))⁻¹ * ∫⁻ γ, lineIntegral (g n) γ ∂P n :=
        lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hcs).ne')
    _ ≤ _ := by gcongr

end CriticalFK.P571

#print axioms CriticalFK.P571.exit_bound
#print axioms CriticalFK.P571.step_charge
