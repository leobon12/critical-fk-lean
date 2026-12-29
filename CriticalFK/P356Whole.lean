import CriticalFK.P356Prob
import CriticalFK.P356Zoom
import CriticalFK.P356Dirichlet
import LQGMetric.Papers.DG.L2_2C

/-! Exponential tails of the logarithm of the mass of `B(0,1/4)` for the pinned whole-plane field:
the field in the unit disk is a zero-boundary field plus a harmonic function with Gaussian tails. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open MoT.Anc (ballW)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356
open P94 (ExpTail)

theorem unit_eq : S16.unitWindow = ballW 0 1 :=
  TopologicalSpace.Opens.ext Metric.isOpen_ball.interior_eq

theorem restrictTo_eq (V : Window) (h : PlaneField) :
    restrictField V h = LQGMetric.restrictTo V h := by
  refine MoT.S03S2.fext fun φ => ?_
  rw [MoT.S03F1.restrict_eval le_top]
  refine congrArg h (DFunLike.ext _ _ fun z => ?_)
  rw [MoT.S03F1.asTest_apply le_top]
  simp [TestFunction.monoCLM_apply]

theorem expTail_of_gauss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {E : ℝ → Set Ω} {a₀ a₁ : ℝ} (ha : 0 < a₁)
    (h : ∀ A : ℝ, 0 ≤ A → P (E A) ≤ ENNReal.ofReal (a₀ * Real.exp (-a₁ * A ^ 2))) :
    ExpTail P E := by
  refine ⟨max a₀ 0 * Real.exp a₁ + 1, a₁, by positivity, ha, fun b => ?_⟩
  rcases le_or_gt 0 b with hb | hb
  · refine (h b hb).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : Real.exp (-a₁ * b ^ 2) ≤ Real.exp a₁ * Real.exp (-(a₁ * b)) := by
      rw [← Real.exp_add]
      have h2 := mul_nonneg ha.le (sq_nonneg (b - 1))
      have h3 := mul_nonneg ha.le (sq_nonneg b)
      exact Real.exp_le_exp.2 (by nlinarith)
    calc a₀ * Real.exp (-a₁ * b ^ 2) ≤ max a₀ 0 * Real.exp (-a₁ * b ^ 2) := by
          gcongr; exact le_max_left _ _
      _ ≤ max a₀ 0 * (Real.exp a₁ * Real.exp (-(a₁ * b))) := by gcongr
      _ ≤ _ := by nlinarith [Real.exp_pos (-(a₁ * b))]
  · refine prob_le_one.trans (ENNReal.one_le_ofReal.2 ?_)
    have h1 : 1 ≤ Real.exp (-(a₁ * b)) := Real.one_le_exp (by nlinarith)
    have h2 : 0 ≤ max a₀ 0 * Real.exp a₁ := by positivity
    nlinarith

theorem whole_tails :
    Up S01.wholePlaneLaw (fun h => S01.criticalChaos (restrictField S16.unitWindow h)
      (Metric.ball (0 : ℂ) (1/4))) ∧
    Lo S01.wholePlaneLaw (fun h => S01.criticalChaos (restrictField S16.unitWindow h)
      (Metric.ball (0 : ℂ) (1/4))) := by
  rw [unit_eq]
  have hP := P52.wholePlane_probability
  have hBK : Metric.closedBall (0 : ℂ) (1/4) ⊆ (ballW 0 1 : Set ℂ) :=
    Metric.closedBall_subset_ball (by norm_num)
  have hdis : Disjoint (ballW 0 1 : Set ℂ) (Metric.sphere 0 1) :=
    Set.disjoint_left.2 fun z hz hs => by
      have h1 : dist z 0 < 1 := hz
      have h2 : dist z 0 = 1 := hs
      linarith
  obtain ⟨hh', hz, hdec, hharm, -, hzb, a₀, a₁, ha₁, htail⟩ :=
    LQGMetric.DG.L22.dg_lemma22 P40.wholePlaneLaw_normalized hdis Metric.isBounded_ball
      (isCompact_closedBall (0 : ℂ) (1/4)) hBK
  let E : ℝ → Set PlaneField := fun A => {ω | ∃ g : ℂ → ℝ,
    InnerProductSpace.HarmonicOnNhd g (ballW 0 1 : Set ℂ) ∧
    (∀ φ : LQGMetric.TestOn (ballW 0 1), LQGMetric.restrictTo (ballW 0 1) (hh' ω) φ =
      ∫ x, g x * φ x) ∧ ∃ z ∈ Metric.closedBall (0 : ℂ) (1/4), A < |g z|}
  have hE : ExpTail S01.wholePlaneLaw E := expTail_of_gauss ha₁ htail
  have hZm := hzb.measurable
  have hZl := Lib.N25_2.map_eq_gffLaw_zero
    (LQGMetric.zbAdmissible_of_isBounded Metric.isBounded_ball) hzb
  let F : Fld (ballW 0 1) → ℝ≥0∞ := fun T => S01.criticalChaos T (Metric.ball (0 : ℂ) (1/4))
  have hF : Measurable F := (Measure.measurable_coe measurableSet_ball).comp
    (P53.measurable_criticalChaos _)
  obtain ⟨p, hp, hpos⟩ := dirichlet_pos
  have hneg := dirichlet_neg one_pos
  rw [← hZl, lintegral_map (hF.pow_const _) hZm] at hpos hneg
  have hU := up_of_moment (hF.comp hZm) hp hpos
  have hL := lo_of_moment (hF.comp hZm) one_pos hneg
  have key : ∀ᵐ h ∂S01.wholePlaneLaw, ∀ A : ℝ, h ∉ E A →
      F (restrictField (ballW 0 1) h) ≤
        ENNReal.ofReal (Real.exp (2 * A)) * F (LQGMetric.restrictTo (ballW 0 1) (hz h)) ∧
      ENNReal.ofReal (Real.exp (-(2 * A))) * F (LQGMetric.restrictTo (ballW 0 1) (hz h)) ≤
        F (restrictField (ballW 0 1) h) := by
    filter_upwards [hharm] with h ⟨g, hg, hrep⟩ A hA
    have hgc : ContinuousOn g (points (ballW 0 1)) := fun w hw =>
      (hg w hw).1.continuousAt.continuousWithinAt
    have h1 : restrictField (ballW 0 1) h =
        LQGMetric.restrictTo (ballW 0 1) (hz h) + regular (ballW 0 1) g := by
      rw [restrictTo_eq]
      refine MoT.S03S2.fext fun φ => ?_
      rw [MoT.S03S2.add_app, MoT.S03S2.reg_apply (MoT.S03S2.loc_cont hgc), ← hrep φ]
      have h2 : h = hh' h + hz h := hdec h
      conv_lhs => rw [h2]
      exact add_comm _ _
    have h3 : ∀ w ∈ Metric.ball (0 : ℂ) (1/4), |g w| ≤ A := fun w hw => by
      by_contra hc
      exact hA ⟨g, hg, hrep, w, Metric.ball_subset_closedBall hw, not_le.1 hc⟩
    have h4 : ∀ w ∈ Metric.ball (0 : ℂ) (1/4), w ∈ points (ballW 0 1) := fun w hw =>
      hBK (Metric.ball_subset_closedBall hw)
    simp only [F, h1, weyl' _ hgc]
    constructor
    · rw [withDensity_apply _ measurableSet_ball, ← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_ball fun w hw =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [indicator_of_mem (h4 w hw)]
      linarith [(abs_le.1 (h3 w hw)).2]
    · refine MoT.S03A9A.dens_ge measurableSet_ball fun w hw =>
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
      rw [indicator_of_mem (h4 w hw)]
      linarith [(abs_le.1 (h3 w hw)).1]
  constructor
  · refine P94.ExpTail.union hE hU (u := 1/4) (v := 1/2) (by norm_num) (by norm_num) fun b _ => ?_
    filter_upwards [key] with h hk hb
    by_contra hc
    rw [mem_union, not_or] at hc
    have h1 := (hk _ hc.1).1
    have h2 : F (LQGMetric.restrictTo (ballW 0 1) (hz h)) ≤
      ENNReal.ofReal (Real.exp (1 / 2 * b)) := not_lt.1 hc.2
    refine absurd hb (not_lt.2 (h1.trans ((mul_le_mul_right h2 _).trans ?_)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  · refine P94.ExpTail.union hE hL (u := 1/4) (v := 1/2) (by norm_num) (by norm_num) fun b _ => ?_
    filter_upwards [key] with h hk hb
    by_contra hc
    rw [mem_union, not_or] at hc
    have h1 := (hk _ hc.1).2
    have h2 : ENNReal.ofReal (Real.exp (-(1 / 2 * b))) ≤
      F (LQGMetric.restrictTo (ballW 0 1) (hz h)) := not_lt.1 hc.2
    refine absurd hb (not_lt.2 (le_trans ?_ ((mul_le_mul_right h2 _).trans h1)))
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

end CriticalFK.P356
