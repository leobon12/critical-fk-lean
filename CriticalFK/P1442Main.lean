import CriticalFK.P1442Orient
import CriticalFK.P541Plan
import CriticalFK.P351Main
import CriticalFK.F01Invariance

/-! P1442: `P541.Gap3`, the metric criterion for the limit of the charts on the plane (p. 149). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1442
open CriticalFK.S15 CriticalFK.P29 CriticalFK.P541 CriticalFK.P350

section limit
variable {f : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {μ : ST2.Sphere ≃ₜ ST2.Sphere} {G : ℂ → ℂ}

/-- Uniform convergence in the plane on a disc. -/
theorem planar_uniform (hl : PlaneLimit f μ G) (x : ℂ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ Metric.closedBall x R, ((f n).trans μ) (pt z) ≠ pole ∧
      ‖S16.planarVersion ((f n).trans μ) z - G z‖ < ε := by
  classical
  have hA : IsCompact ((fun z => (pt (G z) : ST2.Sphere)) '' Metric.closedBall x R) :=
    (isCompact_closedBall x R).image (OnePoint.continuous_coe.comp hl.cont)
  have hne : ∀ p ∈ (fun z => (pt (G z) : ST2.Sphere)) '' Metric.closedBall x R, p ≠ pole := by
    rintro _ ⟨z, hz, rfl⟩; exact OnePoint.coe_ne_infty _
  let φ : ST2.Sphere → ℝ := fun p => if p = pole then 1 else 0
  have hφ : ∀ p ∈ (fun z => (pt (G z) : ST2.Sphere)) '' Metric.closedBall x R, ContinuousAt φ p := by
    intro p hp
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isOpen_ne.mem_nhds (hne p hp)] with q hq
    exact (ite_eq_right hq).symm
  have hu := hl.unif _ (isCompact_closedBall x R)
  have h1 := hu _ (hA.uniformContinuousAt_of_continuousAt φ hφ (Metric.dist_mem_uniformity one_pos))
  have h2 := hu _ (hA.uniformContinuousAt_of_continuousAt P30.val
    (fun p hp => P30.continuousAt_val (hne p hp)) (Metric.dist_mem_uniformity hε))
  filter_upwards [h1, h2] with n h1 h2 z hz
  refine ⟨fun e => ?_, ?_⟩
  · have h3 : dist (φ (pt (G z))) (φ (μ (f n (pt z)))) < 1 := h1 z hz (mem_image_of_mem _ hz)
    have e' : μ (f n (pt z)) = pole := e
    have h4 : (pt (G z) : ST2.Sphere) ≠ pole := OnePoint.coe_ne_infty _
    simp [φ, e', h4] at h3
  · have h3 : dist (P30.val (pt (G z))) (P30.val (μ (f n (pt z)))) < ε :=
      h2 z hz (mem_image_of_mem _ hz)
    rw [dist_comm, dist_eq_norm] at h3
    exact h3

theorem planar_tendsto (hl : PlaneLimit f μ G) (z : ℂ) :
    Tendsto (fun n => S16.planarVersion ((f n).trans μ) z) atTop (𝓝 (G z)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [planar_uniform hl z 0 hε] with n hn
  rw [dist_eq_norm]
  exact (hn z (Metric.mem_closedBall_self le_rfl)).2

/-- The quarter bound of the limit, with one constant on each ball. -/
theorem quarter_limit (hb : PlaneBudgets f) (hl : PlaneLimit f μ G) (R : ℝ) :
    ∃ K : ℝ≥0, S16.HasQuarterBound G (Metric.ball 0 R) K := by
  obtain ⟨c₀, hc₀, hring⟩ := hb.rings_trans hl.mobius (Metric.closedBall 0 (R + 1))
    (isCompact_closedBall _ _)
  obtain ⟨Λ, hΛ, hc⟩ : ∃ Λ : ℝ, 0 < Λ ∧ ENNReal.ofReal (2 * Real.pi / Λ) < c₀ := by
    obtain ⟨q, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc₀
    have hq : (0 : ℝ) < q := by exact_mod_cast h1
    have hpi := Real.pi_pos
    refine ⟨2 * Real.pi / q, by positivity, ?_⟩
    rwa [show 2 * Real.pi / (2 * Real.pi / (q : ℝ)) = q by field_simp, ENNReal.ofReal_coe_nnreal]
  refine ⟨(Real.exp Λ).toNNReal, fun x hx => ⟨1, one_pos, fun r hr hr1 => ?_⟩⟩
  have hev : ∀ᶠ n in atTop, c₀ ≤
      S16.imageEL ((f n).trans μ) (S16.planarRing x (r / 2) (2 * (r / 2))) :=
    hring x (r / 2) (by positivity) (by
      rw [mul_div_cancel₀ r two_ne_zero]
      refine Metric.closedBall_subset_closedBall' ?_
      have := Metric.mem_ball.1 hx
      linarith)
  have key : ∀ y ∈ Metric.sphere x (r / 4), ∀ z ∈ Metric.sphere x r,
      ‖G y - G x‖ ≤ Real.exp Λ * ‖G z - G x‖ := by
    intro y hy z hz
    have tx := planar_tendsto hl x
    refine le_of_tendsto_of_tendsto ((planar_tendsto hl y).sub tx).norm
      (((planar_tendsto hl z).sub tx).norm.const_mul _) ?_
    filter_upwards [hev, planar_uniform hl x r one_pos] with n h1 h2
    exact P351.quarter_one ((f n).trans μ) hr hΛ hc h1 (fun w hw => (h2 w hw).1) hy hz
  refine iSup_le fun y => ?_
  rw [S16.innerRadius, ENNReal.mul_iInf_of_ne (by
    simpa using Real.exp_pos Λ) ENNReal.coe_ne_top]
  refine le_iInf fun z => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ ENNReal.ofReal (Real.exp Λ) * _
  rw [← ENNReal.ofReal_mul (Real.exp_pos Λ).le]
  exact ENNReal.ofReal_le_ofReal (key y y.2 z z.2)

/-- The limit turns every circle positively. -/
theorem localTurn_limit (ho : ∀ n, S16.PositiveOrientation (f n)) (hl : PlaneLimit f μ G) (x : ℂ) :
    LocalTurn G x (2 * Real.pi * Complex.I) := by
  refine ⟨1, one_pos, fun r hr _ => ?_⟩
  have hm : ∀ t, circleLoop x r t ∈ Metric.closedBall x r := fun t => by
    rw [Metric.mem_closedBall, circleLoop_dist x hr.le]
  have hxB : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr.le
  let γ : Curve ℂ := ⟨fun t => G (circleLoop x r t) - G x,
    (hl.cont.comp (circleLoop x r).continuous).sub continuous_const⟩
  have hγ : ∀ t, γ t ≠ 0 := fun t e => circleLoop_ne x hr t (hl.inj (sub_eq_zero.1 e))
  obtain ⟨t₀, -, ht₀⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := Time))
    (γ.continuous.norm.continuousOn)
  have hmin : ∀ t, ‖γ t₀‖ ≤ ‖γ t‖ := fun t => ht₀ (mem_univ t)
  have hε : 0 < ‖γ t₀‖ / 2 := half_pos (norm_pos_iff.2 (hγ t₀))
  obtain ⟨n, hn⟩ := (planar_uniform hl x r hε).exists
  set F := (f n).trans μ with hF
  have hfr : ∀ z ∈ Metric.closedBall x r, F (pt z) ≠ pole := fun z hz => (hn z hz).1
  let η : Curve ℂ := ⟨fun t => S16.planarVersion F (circleLoop x r t) - S16.planarVersion F x,
    ((P351.continuousOn_planar F hfr).comp_continuous (circleLoop x r).continuous hm).sub
      continuous_const⟩
  have hη : HasTurn η (2 * Real.pi * Complex.I) :=
    P351.LocalTurn.at_radius hr (P351.continuousOn_planar _ hfr) (P351.injOn_planar _ hfr)
      (positiveOrientation_localTurn F (positive_trans (ho n) hl.mobius) (hfr x hxB))
  refine (hasTurn_perturb γ η ?_ ?_ (fun t => ?_) _).2 hη
  · change G (circleLoop x r 1) - _ = G (circleLoop x r 0) - _
    rw [circleLoop_closed]
  · change S16.planarVersion F (circleLoop x r 1) - _ = S16.planarVersion F (circleLoop x r 0) - _
    rw [circleLoop_closed]
  · refine lt_of_lt_of_le ?_ (hmin t)
    have h1 := (hn _ (hm t)).2
    have h2 := (hn x hxB).2
    have e : η t - γ t = (S16.planarVersion F (circleLoop x r t) - G (circleLoop x r t)) -
        (S16.planarVersion F x - G x) := by
      change (S16.planarVersion F (circleLoop x r t) - S16.planarVersion F x) -
        (G (circleLoop x r t) - G x) = _
      ring
    rw [e]
    linarith [norm_sub_le (S16.planarVersion F (circleLoop x r t) - G (circleLoop x r t))
      (S16.planarVersion F x - G x)]

end limit

/-- The limit on a ball as a chart (invariance of domain). -/
theorem exists_chart {G : ℂ → ℂ} (hc : Continuous G) (hi : Function.Injective G) (R : ℝ) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ, (e : ℂ → ℂ) = G ∧ e.source = Metric.ball 0 R := by
  have h : IsOpenEmbedding G := .of_continuous_injective_isOpenMap hc hi fun U hU =>
    IGBlueprint.Lib.N11_4Tfr.isOpen_image hU hc.continuousOn hi.injOn
  refine ⟨(h.toOpenPartialHomeomorph G).restr (Metric.ball 0 R), rfl, ?_⟩
  rw [OpenPartialHomeomorph.restr_source, Metric.isOpen_ball.interior_eq]
  simp

/-- **The metric criterion for the limit on the plane.** -/
theorem Gap3_of : CriticalFK.P541.Gap3 := by
  intro f μ G hb ho hl
  have chart : ∀ R : ℝ, ∃ (e : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0), (e : ℂ → ℂ) = G ∧
      e.source = Metric.ball 0 R ∧ ∀ z ∈ e.source, S16.quarterEccentricity e z ≤ (K : ℝ≥0∞) := by
    intro R
    obtain ⟨K, hK⟩ := quarter_limit hb hl R
    obtain ⟨e, he, hs⟩ := exists_chart hl.cont hl.inj R
    exact ⟨e, K, he, hs, by rw [he, hs]; exact quarter_bound_of_eventual hK⟩
  refine ⟨fun φ i => ?_, ?_⟩
  · obtain ⟨R, hR⟩ := φ.hasCompactSupport.isBounded.subset_ball (0 : ℂ)
    obtain ⟨e, K, he, hs, hq⟩ := chart R
    let U : Window := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
    let ψ : Test U := ⟨φ, φ.contDiff, φ.hasCompactSupport, hR⟩
    have h := weak_derivative_of_quarter_bound e K hq (U := U) hs.ge ψ i
    rw [he] at h
    exact h
  · have h : ∀ n : ℕ, ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) n → DifferentiableAt ℝ G z ∧
        0 < (S16.differentialMatrix (fderiv ℝ G z)).det := by
      intro n
      obtain ⟨e, K, he, hs, hq⟩ := chart n
      have hd := (metric_criterion e K hq).2.2.2.1
      rw [hs, ae_restrict_iff' measurableSet_ball, he] at hd
      filter_upwards [hd] with z hz hzn
      obtain ⟨h1, h2, -⟩ := hz hzn
      exact ⟨h1, lt_of_le_of_ne
        (determinant_nonneg_of_localTurn (localTurn_limit ho hl z) h1.hasFDerivAt)
        (abs_pos.1 h2).symm⟩
    filter_upwards [ae_all_iff.2 h] with z hz
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
    exact hz n (mem_ball_zero_iff.2 hn)

end CriticalFK.P1442
#print axioms CriticalFK.P1442.Gap3_of
