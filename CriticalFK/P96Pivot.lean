import CriticalFK.P05CircleCell

/-! P96. The circles inside the ball `B(w,s)`, pinned at the circle `(w,s)`, are independent of
the increment between that circle and the circle of radius four around zero, which encloses it. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
open LQGMetric LQGMetric.CircleAvg DFGPS

namespace CriticalFK.P96
open CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- circles in the closed ball `B(w,s)` -/
abbrev InnerIdx (w : ℂ) (s : ℝ) : Type := {p : ℝ × ℂ // 0 < p.1 ∧ ‖p.2 - w‖ + p.1 ≤ s}

def innerProc (H : ℝ → ℂ → Ω → ℝ) (w : ℂ) (s : ℝ) (ω : Ω) (p : InnerIdx w s) : ℝ :=
  H p.1.1 p.1.2 ω - H s w ω

theorem inner_outer_indep (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (w : ℂ) {s : ℝ} (hs : 0 < s) (hw : ‖w‖ + s ≤ 4) :
    IndepFun (innerProc H w s) (fun ω => H s w ω - H 4 0 ω) P := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  let f : InnerIdx w s ⊕ Unit → IncIdx := Sum.elim
    (fun p => ((⟨p.1.1, p.2.1⟩, p.1.2), (⟨s, hs⟩, w)))
    (fun _ => ((⟨s, hs⟩, w), (⟨4, h4⟩, 0)))
  have hG0 := hH.isGaussianProcess hh f
  have hG : IsGaussianProcess (Sum.elim
      (fun (p : InnerIdx w s) ω => innerProc H w s ω p)
      (fun (_ : Unit) ω => H s w ω - H 4 0 ω)) P := by
    convert hG0 using 1
    funext i ω
    cases i <;> rfl
  have hI : IndepFun (fun ω (p : InnerIdx w s) => innerProc H w s ω p)
      (fun ω (_ : Unit) => H s w ω - H 4 0 ω) P := by
    refine hG.indepFun_of_covariance_eq_zero
      (fun i => hG0.aemeasurable (.inl i)) (fun j => hG0.aemeasurable (.inr j)) ?_
    intro p _
    have hw' : ‖w - 0‖ + s ≤ 4 := by simpa using hw
    have hp4 : ‖p.1.2 - 0‖ + p.1.1 ≤ 4 := by
      have h1 := norm_sub_norm_le p.1.2 w
      have h2 := p.2.2
      rw [sub_zero]; linarith
    change cov[fun ω => H p.1.1 p.1.2 ω - H s w ω, fun ω => H s w ω - H 4 0 ω; P] = 0
    rw [covariance_congr_ae (hH.sub_ae_eq p.2.1 hs _ _) (hH.sub_ae_eq hs h4 _ _),
      covariance_cInc hh p.2.1 hs hs h4]
    unfold incCov
    rw [circCov_nested p.2.1 hs p.2.2, circCov_nested p.2.1 h4 hp4,
      circCov_nested hs hs (by simp), circCov_nested hs h4 hw']
    ring
  exact hI.comp measurable_id (measurable_pi_apply ())

omit [MeasurableSpace Ω] in
theorem measurable_inner (H : ℝ → ℂ → Ω → ℝ) (w : ℂ) (s : ℝ) (p : InnerIdx w s) :
    @Measurable Ω ℝ (MeasurableSpace.comap (innerProc H w s) inferInstance) _
      (fun ω => innerProc H w s ω p) :=
  (measurable_pi_apply p).comp (comap_measurable (innerProc H w s))

/-- block suprema are read from the inner circles -/
theorem blockSup_inner (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (R : NNReal)
    {s : ℝ} (h1 : 4 * ρ ≤ s) (h2 : (1 + R) * ρ ≤ s) :
    @Measurable Ω ℝ (MeasurableSpace.comap (innerProc H w s) inferInstance) _
      (blockSup H ρ w R) := by
  obtain ⟨v, hv⟩ := exists_dense_seq (BlkIdx R)
  let a : BlkIdx R → InnerIdx w s := fun i => ⟨(ρ * i.1.1, w + ρ • i.1.2),
    mul_pos hρ i.r_pos, by
      change ‖w + ρ • i.1.2 - w‖ + ρ * i.1.1 ≤ s
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
      have e1 := mul_le_mul_of_nonneg_left i.norm_le hρ.le
      have e2 := mul_le_mul_of_nonneg_left i.r_le hρ.le
      nlinarith⟩
  let b : InnerIdx w s := ⟨(4 * ρ, w), by positivity, by simpa using h1⟩
  have he : blockSup H ρ w R = fun ω => ⨆ n,
      |innerProc H w s ω (a (v n)) - innerProc H w s ω b| := by
    funext ω
    have e := SupTail.iSup_eq_iSup_seq (fun ω => (circleBlock_cont hH hρ w R ω).abs) hv ω
    rw [blockSup, e]
    refine iSup_congr fun n => ?_
    congr 1
    simp only [innerProc, circleBlock, a, b]
    ring
  rw [he]
  exact Measurable.iSup fun n => continuous_abs.measurable.comp
    ((measurable_inner H w s (a (v n))).sub (measurable_inner H w s b))

/-- start, stopped path and residual -/
theorem start_indep (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (hw : ‖w‖ ≤ 1) (t : ℝ≥0) (hρt : 4 * ρ = Real.exp (-(t : ℝ))) :
    IndepFun (fun ω => H 1 w ω - H 4 0 ω)
      (fun ω => (stopPath t (-radialPath hH w ω), blockSup H ρ w 1 ω)) P := by
  have h1 : 4 * ρ ≤ 1 := by
    rw [hρt]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 t.2)
  have hi := inner_outer_indep hh hH w one_pos (by linarith)
  have hV := blockSup_inner hH hρ w 1 h1 (by norm_num; linarith)
  have hY : @Measurable Ω C(ℝ≥0, ℝ) (MeasurableSpace.comap (innerProc H w 1) inferInstance) _
      (fun ω => stopPath t (-radialPath hH w ω)) := by
    let _ : MeasurableSpace Ω := MeasurableSpace.comap (innerProc H w 1) inferInstance
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    let p : InnerIdx w 1 := ⟨(Real.exp (-(min u t : ℝ≥0) : ℝ), w), Real.exp_pos _, by
      rw [sub_self, norm_zero, zero_add]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (min u t).2)⟩
    exact (measurable_inner H w 1 p).neg
  rw [IndepFun_iff_Indep] at hi ⊢
  exact (indep_of_indep_of_le_left hi (hY.prodMk hV).comap_le).symm

/-! ## Gaussian moments -/

lemma lintegral_exp_gauss {X : Ω → ℝ} (hX : AEMeasurable X P) {v : ℝ≥0}
    (hl : P.map X = gaussianReal 0 v) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P = ENNReal.ofReal (Real.exp (v * c ^ 2 / 2)) := by
  have hi : Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal c
  have hm := mgf_gaussianReal (p := gaussianReal 0 v) (X := id) (μ := 0) (v := v) HasLaw.id c
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (c * X ω)) ∂P =
      ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂gaussianReal 0 v := by
    rw [← hl, lintegral_map' (by fun_prop) hX]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => (Real.exp_pos _).le)]
  congr 1
  simpa [mgf] using hm

lemma inc_law (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) {r s : ℝ} (hr : 0 < r)
    (hs : 0 < s) (z w : ℂ) :
    AEMeasurable (fun ω => H r z ω - H s w ω) P ∧
    P.map (fun ω => H r z ω - H s w ω) = gaussianReal 0 (incCov z r w s z r w s).toNNReal ∧
    Var[fun ω => H r z ω - H s w ω; P] = incCov z r w s z r w s := by
  have he := hH.sub_ae_eq hr hs z w
  exact ⟨(measurable_cInc hh r z s w).aemeasurable.congr he.symm,
    (Measure.map_congr he).trans (map_cInc hh hr hs z w).1,
    (variance_congr he).trans (map_cInc hh hr hs z w).2⟩

/-- exponential moment of the absolute value, uniform over the centres -/
lemma start_moment (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H) (w : ℂ)
    (hw : ‖w‖ ≤ 1) (c : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (c * |H 1 w ω - H 4 0 ω|)) ∂P ≤
      ENNReal.ofReal (2 * Real.exp (4 * c ^ 2)) := by
  obtain ⟨hm, hl, hv⟩ := inc_law hh hH one_pos (show (0:ℝ) < 4 by norm_num) w 0
  have hv8 : ((incCov w 1 0 4 w 1 0 4).toNNReal : ℝ) ≤ 8 := by
    rw [Real.coe_toNNReal']
    refine max_le ((incCov_self_le one_pos (by norm_num) w 0).trans ?_) (by norm_num)
    rw [min_eq_left (by norm_num), sub_zero]
    norm_num; linarith
  have hb : ∀ d : ℝ, d ^ 2 = c ^ 2 →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (d * (H 1 w ω - H 4 0 ω))) ∂P ≤
        ENNReal.ofReal (Real.exp (4 * c ^ 2)) := by
    intro d hd
    rw [lintegral_exp_gauss hm hl, hd]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg c]
  calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (c * (H 1 w ω - H 4 0 ω))) +
        ENNReal.ofReal (Real.exp (-c * (H 1 w ω - H 4 0 ω)))) ∂P := by
        refine lintegral_mono fun ω => ?_
        rcases abs_choice (H 1 w ω - H 4 0 ω) with e | e
        · rw [e]; exact le_self_add
        · rw [e, mul_neg, ← neg_mul]; exact le_add_self
    _ = _ := lintegral_add_left' (by fun_prop) _
    _ ≤ ENNReal.ofReal (Real.exp (4 * c ^ 2)) + ENNReal.ofReal (Real.exp (4 * c ^ 2)) :=
        add_le_add (hb c rfl) (hb (-c) (by ring))
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le, two_mul]

end CriticalFK.P96
