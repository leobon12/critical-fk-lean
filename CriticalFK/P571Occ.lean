import CriticalFK.P571Charge
import CriticalFK.P327Occupation

/-! P571: the arclength of a weak limit of the retimed flows is at most C times the root of the area. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P571
open CriticalFK.S15 CriticalFK.P30

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Measure X} {ψ : ℕ → C(X, ℂ)} {D : ℕ → Set X} {b : ℕ → ℝ}
  {P : ℕ → Measure (Curve X)} {c C a : ℝ}

/-- The laws of the retimed projected curves. -/
def clocked (ψ : ℕ → C(X, ℂ)) (P : ℕ → Measure (Curve X)) (n : ℕ) : Measure (Curve ℂ) :=
  ((P n).map fun γ => (ψ n).comp γ).map retimedPath

theorem clocked_eq (ψ : ℕ → C(X, ℂ)) (P : ℕ → Measure (Curve X)) (n : ℕ) :
    clocked ψ P n = (P n).map fun γ => retimedPath ((ψ n).comp γ) :=
  Measure.map_map P328.measurable_retimed (comp_measurable (ψ n))

theorem flowIn_clocked (h : FlowData A ψ D b P c C a) (n : ℕ) :
    FlowIn (clocked ψ P n) (Metric.closedBall 10 3) 1 :=
  P327.retimed_flow Metric.isClosed_closedBall (flowIn h n)

theorem flowIn_limit {μ : ℕ → Measure (Curve ℂ)} {Q : Measure (Curve ℂ)}
    (hμ : ∀ n, FlowIn (μ n) (Metric.closedBall 10 3) 1) (hw : S09.FiniteWeakly μ Q) :
    FlowIn Q (Metric.closedBall 10 3) 1 := by
  obtain ⟨hν, ht⟩ := weak_prob (fun n => (hμ n).1) hw
  refine ⟨hν, le_antisymm prob_le_one ?_⟩
  have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht
    (P327.closed_flow_set (K := Metric.closedBall 10 3) Metric.isClosed_closedBall 1)
  refine le_trans (le_of_eq ?_) h1
  have : (fun n => μ n {γ | range γ ⊆ Metric.closedBall 10 3 ∧
      1 ≤ dist (γ ⟨0, by norm_num⟩) (γ ⟨1, by norm_num⟩)}) = fun _ => (1 : ℝ≥0∞) :=
    funext fun n => (hμ n).2
  exact ((congrArg (fun f => limsup f atTop) this).trans (limsup_const _)).symm

/-- Bound for one level and one set whose closure is in the test disk. -/
theorem step_limit (h : FlowData A ψ D b P c C a) {r : ℕ → ℕ} (hr : StrictMono r)
    {Q : Measure (Curve ℂ)} (hQ : S09.FiniteWeakly (fun j => clocked ψ P (r j)) Q)
    {V : Set ℂ} (hV : IsOpen V) (hVc : closure V ⊆ Metric.ball 10 5) (m : ℕ) :
    ∫⁻ β, step m V β ∂Q ≤
      (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (4 * C) * volume (closure V)) ^ (1 / 2 : ℝ) := by
  have hc0 := (ENNReal.ofReal_pos.2 h.c_pos).ne'
  have hfirst : ∀ᶠ N : ℕ in atTop, ∫⁻ β, step m V β ∂Q ≤ (ENNReal.ofReal c)⁻¹ *
      ((ENNReal.ofReal (4 * C) * volume (enlargement V (C * Real.exp (-a * N)))) ^ (1 / 2 : ℝ) +
        2 ^ m * ENNReal.ofReal (C * Real.exp (-a * N))) := by
    filter_upwards [h.budget V hV hVc] with N ⟨g, hg⟩
    refine (lintegral_lsc_le_liminf (fun j => (flowIn_clocked h (r j)).1) hQ (lsc_step m hV)
      (step_lt_top m V)).trans ?_
    refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
    filter_upwards [hr.tendsto_atTop.eventually hg] with j hj
    obtain ⟨σ, hσ, hE⟩ := h.flow (r j)
    have hm := mean_charge hσ hE hj.1 hj.2.2.1
    have hmeas : Measurable fun γ : Curve X => retimedPath ((ψ (r j)).comp γ) :=
      P328.measurable_retimed.comp (comp_measurable _)
    have hprob := h.prob (r j)
    rw [clocked_eq, lintegral_map (lsc_step m hV).measurable hmeas]
    calc _ ≤ ∫⁻ γ, (ENNReal.ofReal c)⁻¹ * (lineIntegral (g (r j)) γ +
          2 ^ m * ENNReal.ofReal (C * Real.exp (-a * N))) ∂P (r j) := by
          refine lintegral_mono_ae ?_
          filter_upwards [h.paths (r j)] with γ hγ
          rw [mul_comm, ← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl hc0)
            (Or.inl ENNReal.ofReal_ne_top), mul_comm]
          exact step_charge h.c_pos (fun γ' h1 h2 => (hj.2.2.2 γ' h1 h2).1) hγ.1 m
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hc0),
            lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
          gcongr
  have hlim : Tendsto (fun N : ℕ => (ENNReal.ofReal c)⁻¹ *
      ((ENNReal.ofReal (4 * C) * volume (enlargement V (C * Real.exp (-a * N)))) ^ (1 / 2 : ℝ) +
        2 ^ m * ENNReal.ofReal (C * Real.exp (-a * N)))) atTop (𝓝 ((ENNReal.ofReal c)⁻¹ *
      ((ENNReal.ofReal (4 * C) * volume (closure V)) ^ (1 / 2 : ℝ) + 2 ^ m * ENNReal.ofReal 0))) := by
    have he := err_tendsto h.a_pos C
    have he' : Tendsto (fun N : ℕ => C * Real.exp (-a * N)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨he, Eventually.of_forall fun N => mul_pos h.C_pos (Real.exp_pos _)⟩
    have hfin : volume (Metric.thickening 1 V) ≠ ∞ := by
      refine ((measure_mono (t := Metric.ball (10 : ℂ) 6) fun z hz => ?_).trans_lt
        measure_ball_lt_top).ne
      obtain ⟨y, hy, hz⟩ := Metric.mem_thickening_iff.1 hz
      have := Metric.mem_ball.1 (hVc (subset_closure hy))
      rw [Metric.mem_ball]; linarith [dist_triangle z y 10]
    have hvol : Tendsto (fun N : ℕ => volume (enlargement V (C * Real.exp (-a * N)))) atTop
        (𝓝 (volume (closure V))) := by
      refine ((tendsto_measure_thickening ⟨1, one_pos, hfin⟩).comp he').congr fun N => ?_
      simp only [Function.comp, enlargement, Metric.thickening_eq_biUnion_ball]
    refine ENNReal.Tendsto.const_mul (Tendsto.add ?_ ?_) (Or.inr (ENNReal.inv_ne_top.2 hc0))
    · exact ((ENNReal.continuous_rpow_const.tendsto _).comp
        (ENNReal.Tendsto.const_mul hvol (Or.inr ENNReal.ofReal_ne_top)))
    · exact ENNReal.Tendsto.const_mul ((ENNReal.continuous_ofReal.tendsto _).comp he)
        (Or.inr (by simp))
  have := ge_of_tendsto hlim hfirst
  simpa using this

/-- The constant of the square-root bound. -/
def occConst (c C : ℝ) : ℝ := Real.sqrt (4 * C) / c

theorem occ_const (hc : 0 < c) (hC : 0 < C) (v : ℝ≥0∞) :
    (ENNReal.ofReal c)⁻¹ * (ENNReal.ofReal (4 * C) * v) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (occConst c C) * v ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity)
    (by norm_num), ← mul_assoc, ← ENNReal.ofReal_inv_of_pos hc,
    ← ENNReal.ofReal_mul (inv_pos.2 hc).le, occConst, Real.sqrt_eq_rpow, div_eq_inv_mul (_ ^ _) c]

theorem occupation_open (h : FlowData A ψ D b P c C a) {r : ℕ → ℕ} (hr : StrictMono r)
    {Q : Measure (Curve ℂ)} (hQ : S09.FiniteWeakly (fun j => clocked ψ P (r j)) Q)
    {U : Set ℂ} (hU : IsOpen U) :
    ∫⁻ β, arcMeasure β U ∂Q ≤ ENNReal.ofReal (occConst c C) * volume U ^ (1 / 2 : ℝ) := by
  have hflow := flowIn_limit (fun j => flowIn_clocked h (r j)) hQ
  have := hflow.1
  -- sets whose closure lies in the test disk
  have hin : ∀ V : Set ℂ, IsOpen V → closure V ⊆ Metric.ball 10 5 →
      ∫⁻ β, arcMeasure β V ∂Q ≤
        ENNReal.ofReal (occConst c C) * volume (closure V) ^ (1 / 2 : ℝ) := by
    intro V hV hVc
    calc _ ≤ ∫⁻ β, liminf (fun m => step m V β) atTop ∂Q :=
          lintegral_mono fun β => arcMeasure_le_liminf_step β hV
      _ ≤ liminf (fun m => ∫⁻ β, step m V β ∂Q) atTop :=
          lintegral_liminf_le fun m => (lsc_step m hV).measurable
      _ ≤ _ := by
          rw [← occ_const h.c_pos h.C_pos]
          exact liminf_le_of_frequently_le' (Eventually.frequently
            (Eventually.of_forall fun m => step_limit h hr hQ hV hVc m))
  set W := U ∩ Metric.ball (10 : ℂ) 4 with hW
  have hWo : IsOpen W := hU.inter Metric.isOpen_ball
  have hWne : (Wᶜ).Nonempty := ⟨0, fun h0 => by
    have := Metric.mem_ball.1 h0.2
    rw [dist_comm, Complex.dist_eq] at this; norm_num at this⟩
  let V : ℕ → Set ℂ := fun i => {x | 1 / ((i : ℝ) + 1) < Metric.infDist x Wᶜ}
  have hVo : ∀ i, IsOpen (V i) := fun i =>
    isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
  have hVcl : ∀ i, closure (V i) ⊆ W := by
    intro i x hx
    have h1 : closure (V i) ⊆ {x | 1 / ((i : ℝ) + 1) ≤ Metric.infDist x Wᶜ} :=
      closure_minimal (fun y (hy : 1 / ((i : ℝ) + 1) < Metric.infDist y Wᶜ) => hy.le)
        (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    by_contra hxW
    have h2 : 1 / ((i : ℝ) + 1) ≤ Metric.infDist x Wᶜ := h1 hx
    rw [Metric.infDist_zero_of_mem hxW] at h2
    have : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    linarith
  have hVm : Monotone V := fun i j hij x (hx : 1 / ((i : ℝ) + 1) < Metric.infDist x Wᶜ) =>
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by simpa using hij)) hx
  have hVU : (⋃ i, V i) = W := by
    refine Subset.antisymm (iUnion_subset fun i => subset_closure.trans (hVcl i)) fun x hx => ?_
    have h1 : 0 < Metric.infDist x Wᶜ :=
      (hWo.isClosed_compl.notMem_iff_infDist_pos hWne).1 (fun h => h hx)
    obtain ⟨i, hi⟩ := exists_nat_one_div_lt h1
    exact mem_iUnion.2 ⟨i, hi⟩
  have hae : ∀ᵐ β : Curve ℂ ∂Q, arcMeasure β U = ⨆ i, arcMeasure β (V i) := by
    have h1 := (mem_ae_iff_prob_eq_one
      (P327.closed_flow_set (K := Metric.closedBall 10 3) Metric.isClosed_closedBall 1).measurableSet).2
      hflow.2
    filter_upwards [h1] with β hβ
    have h2 : arcMeasure β (Metric.ball (10 : ℂ) 4)ᶜ = 0 := arcMeasure_compl_of_open_part β
      fun t _ _ => Metric.closedBall_subset_ball (by norm_num) (hβ.1 (mem_range_self t))
    rw [← hVm.measure_iUnion, hVU, hW, measure_inter_conull' (measure_mono_null (fun z hz => hz.2) h2)]
  rw [lintegral_congr_ae hae, lintegral_iSup (fun i => measurable_arcMeasure_open (hVo i))
    fun i j hij β => measure_mono (hVm hij)]
  refine iSup_le fun i => (hin _ (hVo i) ((hVcl i).trans (inter_subset_right.trans
    (Metric.ball_subset_ball (by norm_num))))).trans ?_
  gcongr
  exact (hVcl i).trans inter_subset_left

theorem occConst_pos (hc : 0 < c) (hC : 0 < C) : 0 < occConst c C :=
  div_pos (Real.sqrt_pos.2 (by linarith)) hc

/-- **Occupation of the limiting flow.** -/
theorem occupation (h : FlowData A ψ D b P c C a) {r : ℕ → ℕ} (hr : StrictMono r)
    {Q : Measure (Curve ℂ)} (hQ : S09.FiniteWeakly (fun j => clocked ψ P (r j)) Q) :
    S15.U8_5_occupation Q := by
  have hflow := flowIn_limit (fun j => flowIn_clocked h (r j)) hQ
  have hpos := occConst_pos h.c_pos h.C_pos
  obtain ⟨h1, h2, h3, h4, h5⟩ := P327.U8_5_occupation_criterion_of Q _ 1 _
    (isCompact_closedBall 10 3) hflow one_pos hpos fun U hU => occupation_open h hr hQ hU
  exact ⟨occConst c C, hpos, fun U hU => h5 U hU.measurableSet, h1, h2, h3, h4⟩

/-- **Tightness of the flows.** -/
theorem tight (h : FlowData A ψ D b P c C a) :
    S15.U8_5_tight (fun n => (P n).map fun γ => (ψ n).comp γ) (Metric.closedBall 10 3) 1 :=
  ⟨exit_bound h, P327.U8_5_tight_criterion_of _ _ 1 (isCompact_closedBall 10 3) one_pos
    (flowIn h) (exit_bound h)⟩

/-- A cluster point of the retimed flows. -/
theorem cluster (h : FlowData A ψ D b P c C a) : ∃ (r : ℕ → ℕ) (Q : Measure (Curve ℂ)),
    StrictMono r ∧ S09.FiniteWeakly (fun j => clocked ψ P (r j)) Q := by
  have ht := P328.U8_5_clock_tight_of _ _ 1 (isCompact_closedBall 10 3) one_pos (flowIn h)
    (exit_bound h)
  let μ : ℕ → ProbabilityMeasure (Curve ℂ) := fun n => ⟨clocked ψ P n, (flowIn_clocked h n).1⟩
  have hc : IsCompact (closure (range μ)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply ht.subset
    rintro ν ⟨p, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨ν, -, j, hj, hlim⟩ := hc.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨j, ν, hj, fun n => by have := (flowIn_clocked h (j n)).1; infer_instance,
    inferInstance, ?_⟩
  intro f hcont hbound
  obtain ⟨M, hM⟩ := hbound.exists_norm_le
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim
    (BoundedContinuousFunction.ofNormedAddCommGroup f hcont M fun x => hM _ (mem_range_self x))

end CriticalFK.P571

#print axioms CriticalFK.P571.occupation
#print axioms CriticalFK.P571.tight
#print axioms CriticalFK.P571.cluster
