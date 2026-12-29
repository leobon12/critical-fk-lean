import CriticalFK.P126Real
import CriticalFK.P03ChartMeasurable
import SupercriticalConformalCovariance.GPull.Existence
import SmallGammaGeodesics.CC.MasterLE
import SmallGammaGeodesics.CC.Master
import SmallGammaGeodesics.CC.Coupling
import MoT.S03S2D

/-! One conformal map: a coupling of a field `X` (whole-plane + continuous) with a field of the same
kind which agrees with the pullback `X ∘ φ + Q log |φ'|` on a ball. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2 SmallGammaGeodesics.CC

variable {φ : ℂ → ℂ} {V U : Window} {c : ℂ} {R R' : ℝ}

theorem nbhd_of (hφ : Conf φ V U) (hR : R' < R) (hs : Metric.closedBall c R ⊆ points V) :
    IsConfNbhd φ (Metric.ball c R) (Metric.ball c R') where
  isOpen_W := Metric.isOpen_ball
  isOpen_V := Metric.isOpen_ball
  isBounded_V := Metric.isBounded_ball
  closure_subset := Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball hR)
  differentiableOn := hφ.diff.mono (Metric.ball_subset_closedBall.trans hs)
  injOn := hφ.inj.mono (Metric.ball_subset_closedBall.trans hs)

theorem integrable_test (G : TestC) (f : C(ℂ, ℝ)) : Integrable fun y => G y * f y :=
  (G.continuous.mul f.continuous).integrable_of_hasCompactSupport G.hasCompactSupport.mul_right

/-- The equation for the pullback in the form of the library. -/
theorem coupling_of_chart (hφ : Conf φ V U) (hR : R' < R) (hs : Metric.closedBall c R ⊆ points V) {x₀ g : DistC}
    {fx cc f : C(ℂ, ℝ)} (hf : ∀ z ∈ Metric.ball c R', f (φ z) = fx (φ z) - cc z)
    (e : restrictTo (ballW c R') (addFun g cc) = chg gamma0 (ballW c R') φ (restrictTo U (addFun x₀ fx))) :
    IsConfCoupling gamma0 φ (Metric.ball c R) (Metric.ball c R') g x₀ f := by
  intro G τ hG hτ
  have hn := nbhd_of hφ hR hs
  have hsV : Metric.ball c R' ⊆ points V := (Metric.ball_subset_ball hR.le).trans (Metric.ball_subset_closedBall.trans hs)
  have hC : Conf φ (ballW c R') U := conf_mono hφ hsV
  have hτs := hτ.tsupport_subset_V hn hG
  let Φ : Test (ballW c R') := ⟨τ, τ.contDiff, τ.hasCompactSupport, hτs⟩
  let Ψ : Test U := ⟨G, G.contDiff, G.hasCompactSupport, hG.trans (hC.maps.image_subset)⟩
  have hp : Lib.N21_2Fin.IsPush φ (ballW c R') Φ Ψ := by
    refine ⟨fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hG h), fun z hz => ?_⟩
    show G (φ z) * ‖deriv φ z‖ ^ 2 = τ z
    rw [hτ z, indicator_of_mem (Metric.ball_subset_ball hR.le hz), mul_comm]
  have e1 := congrArg (fun T : Fld (ballW c R') => T Φ) e
  simp only [chg] at e1
  rw [hp.apply hC.diff hC.inj hC.maps (hC.corr_cont gamma0)] at e1
  have t1 : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := ballW c R') (Ω₂ := ⊤) Φ = τ := by
    ext x; simp [TestFunction.monoCLM_apply]; rfl
  have t2 : TestFunction.monoCLM ℝ (n₁ := ⊤) (n₂ := ⊤) (Ω₁ := U) (Ω₂ := ⊤) Ψ = G := by
    ext x; simp [TestFunction.monoCLM_apply]; rfl
  have l1 : restrictTo (ballW c R') (addFun g cc) Φ = g τ + ∫ x, τ x * cc x := by
    show (g + ofCont cc) (TestFunction.monoCLM ℝ _) = _
    rw [t1]; show g τ + ofCont cc τ = _; rw [ofCont_apply]
  have l2 : restrictTo U (addFun x₀ fx) Ψ = x₀ G + ∫ x, G x * fx x := by
    show (x₀ + ofCont fx) (TestFunction.monoCLM ℝ _) = _
    rw [t2]; show x₀ G + ofCont fx G = _; rw [ofCont_apply]
  have l3 : ∫ z, corr gamma0 φ z * Φ z = LQGMetric.Q gamma0 * ∫ x, Real.log ‖deriv φ x‖ * τ x := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show (MoT.Q gamma0 * Real.log ‖deriv φ x‖) * τ x = _
    rw [mul_assoc]; rfl
  have l4 : ∫ x, τ x * cc x = (∫ x, G x * fx x) - ∫ y, f y * G y := by
    have hψ : ∀ z ∈ Metric.ball c R, Function.invFunOn φ (Metric.ball c R) (φ z) = z := fun z hz => hn.invFunOn_apply hz
    rw [hτ.integral_mul hn hψ hG]
    have e0 : (fun y => f y * G y) = fun y => G y * f y := funext fun y => mul_comm _ _
    rw [e0]
    refine Eq.trans ?_ (integral_sub (integrable_test G fx) (integrable_test G f))
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show G y * cc _ = G y * fx y - G y * f y
    by_cases hy : y ∈ φ '' Metric.ball c R'
    · obtain ⟨z, hz, rfl⟩ := hy
      rw [hψ z (Metric.ball_subset_ball hR.le hz), hf z hz]; ring
    · rw [show G y = 0 from image_eq_zero_of_notMem_tsupport fun h => hy (hG h)]; ring
  rw [l1, l2, l3, l4] at e1
  linarith

theorem ofFun_eq {A : Window} (v : C(A, ℝ)) :
    Distribution.ofFun A (Function.extend Subtype.val v 0) volume ⊤ = regular A (fromC (A := points A) v) := by
  have e : Function.extend Subtype.val v 0 = fromC (A := points A) v := by
    funext z
    by_cases hz : z ∈ points A
    · rw [show z = ((⟨z, hz⟩ : A) : ℂ) from rfl, Subtype.val_injective.extend_apply]
      simp only [fromC, show ((⟨z, hz⟩ : A) : ℂ) ∈ points A from hz, dite_true]
      rfl
    · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, rfl⟩; exact hz a.2)]
      simp only [fromC, hz, dite_false]; rfl
  have hl := loc_cont (fromC_cont (A := points A) v)
  rw [e]
  refine fext fun ψ => ?_
  rw [reg_apply hl]
  refine (Distribution.ofFun_apply hl).trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  exact mul_comm _ _

/-- **The coupling.** -/
theorem exists_coupling (hφ : Conf φ V U) (hR : R' < R) (hs : Metric.closedBall c R ⊆ points V)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → DistC} (hX : IsGFFPlusCont X P) :
    ∃ Q : Measure (DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ)), IsProbabilityMeasure Q ∧
      IsWholePlaneGFF (fun q => q.1) Q ∧ IsWholePlaneGFF (fun q => q.2.2.1) Q ∧
      Q.map (fun q => addFun q.1 q.2.1) = P.map X ∧
      ∀ᵐ q ∂Q, restrictTo (ballW c R') (addFun q.2.2.1 q.2.2.2) =
        chg gamma0 (ballW c R') φ (restrictTo U (addFun q.1 q.2.1)) := by
  obtain ⟨hXm, fx, hfx, hx₀⟩ := hX
  have hn := nbhd_of hφ hR hs
  have hA : ballW c R ≤ V := Metric.ball_subset_closedBall.trans hs
  have hAA : ballW c R' ≤ ballW c R := Metric.ball_subset_ball hR.le
  let B : Window := ⟨φ '' Metric.ball c R, isOpen_image_conf hn.isOpen_W hn.differentiableOn hn.injOn⟩
  have hBU : B ≤ U := by rintro _ ⟨z, hz, rfl⟩; exact hφ.maps (hA hz)
  have hBb : Bornology.IsBounded (B : Set ℂ) :=
    ((isCompact_closedBall c R).image_of_continuousOn (hφ.diff.continuousOn.mono hs)).isBounded.subset
      (image_mono Metric.ball_subset_closedBall)
  have hb : SupercriticalConformalCovariance.IsConformalBijection φ (ballW c R : Set ℂ) (B : Set ℂ) :=
    ⟨hn.differentiableOn, hn.injOn.bijOn_image⟩
  have hr : SupercriticalConformalCovariance.IsDomainRealization B P (fun ω => restrictTo B (X ω)) X fun _ => 0 := by
    refine ⟨(LQGMetric.measurable_restrictTo B).comp hXm, ⟨hXm, fx, hfx, hx₀⟩, measurable_const, ae_of_all _ fun ω => ?_⟩
    rw [ofFun_eq]
    have : regular B (fromC (A := points B) (0 : C(B, ℝ))) = 0 := by
      refine fext fun ψ => ?_
      refine (reg_apply (loc_cont (fromC_cont (A := points B) (0 : C(B, ℝ)))) ψ).trans ?_
      have : ∀ z, fromC (A := points B) (0 : C(B, ℝ)) z = 0 := fun z => by
        unfold fromC; split_ifs <;> rfl
      simp [this]
    rw [this, add_zero]
  obtain ⟨Ω', _, P', π, g₀, kk, hπ, -, ⟨-, cg, hcg, hg⟩, hkk, hae⟩ :=
    SupercriticalConformalCovariance.GPull.exists_confPullback_domainRealization_greenian (ballW c R) B
      (AllChargeCovariance.Plane.isGreenian_of_isBounded Metric.isBounded_ball)
      (AllChargeCovariance.Plane.isGreenian_of_isBounded hBb) φ hb P (LQGMetric.Q gamma0) _ _ _ hr
  have hP' := SupercriticalConformalCovariance.Root.isProbabilityMeasure_of_measurePreserving hπ
  let c' : Ω' → C(ℂ, ℝ) := fun ω => cg ω + cutM hR (kk ω)
  have hc' : Measurable c' := by
    refine ContinuousMap.measurable_iff_eval.2 fun w => ?_
    exact (ContinuousMap.measurable_iff_eval.1 hcg w).add
      (ContinuousMap.measurable_iff_eval.1 ((measurable_cutM hR).comp hkk) w)
  let J : Ω' → DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) := fun ω =>
    (X (π ω) - ofCont (fx (π ω)), fx (π ω), g₀ ω - ofCont (cg ω), c' ω)
  have hπm := hπ.measurable
  have hJ : Measurable J := (hx₀.measurable.comp hπm).prodMk ((hfx.comp hπm).prodMk (hg.measurable.prodMk hc'))
  have hF : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => addFun q.1 q.2.1 :=
    measurable_addFun.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hF' : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => addFun q.2.2.1 q.2.2.2 :=
    measurable_addFun.comp (measurable_snd.comp measurable_snd)
  have m3 : Measurable fun q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) => q.2.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_snd)
  have eX : ∀ ω, addFun (J ω).1 (J ω).2.1 = X (π ω) := fun ω => sub_add_cancel _ _
  refine ⟨P'.map J, (Measure.isProbabilityMeasure_map_iff hJ.aemeasurable).2 hP', ?_, ?_, ?_, ?_⟩
  · refine wpgff_of_map hx₀ measurable_fst ?_
    rw [Measure.map_map measurable_fst hJ, ← hπ.map_eq, Measure.map_map hx₀.measurable hπm]; rfl
  · refine wpgff_of_map hg m3 ?_
    rw [Measure.map_map m3 hJ]; rfl
  · rw [Measure.map_map hF hJ, ← hπ.map_eq, Measure.map_map hXm hπm]
    exact congrArg (fun T => P'.map T) (funext eX)
  · have := LQGMetric.standardBorelSpace_distOn (ballW c R')
    have hC : Conf φ (ballW c R') U := conf_mono hφ (hAA.trans hA)
    have hm : MeasurableSet {q : DistC × C(ℂ, ℝ) × DistC × C(ℂ, ℝ) | restrictTo (ballW c R') (addFun q.2.2.1 q.2.2.2) =
        chg gamma0 (ballW c R') φ (restrictTo U (addFun q.1 q.2.1))} :=
      measurableSet_eq_fun ((LQGMetric.measurable_restrictTo _).comp hF')
        ((measurable_chg gamma0 hC).comp ((LQGMetric.measurable_restrictTo _).comp hF))
    refine (ae_map_iff hJ.aemeasurable hm).2 ?_
    filter_upwards [hae] with ω h1
    show restrictTo (ballW c R') (addFun (g₀ ω - ofCont (cg ω)) (c' ω)) =
      chg gamma0 (ballW c R') φ (restrictTo U (addFun (J ω).1 (J ω).2.1))
    rw [eX, ← rest_restrictTo hAA]
    have e2 : addFun (g₀ ω - ofCont (cg ω)) (c' ω) = addFun (g₀ ω) (cutM hR (kk ω)) := by
      show g₀ ω - ofCont (cg ω) + ofCont (cg ω + cutM hR (kk ω)) = g₀ ω + _
      rw [LQGMetric.DFGPS.T12.ofCont_add', ← add_assoc, sub_add_cancel]
    rw [ofFun_eq, P03.confPullbackField_eq_pullAdd] at h1
    have h2 : chg gamma0 (ballW c R) φ (restrictTo B (X (π ω))) =
        restrictTo (ballW c R) (g₀ ω) + regular (ballW c R) (fromC (A := points (ballW c R)) (kk ω)) := h1
    have h3 := congrArg (restrictField (ballW c R')) h2
    have hCB : Conf φ (ballW c R) B := ⟨hn.differentiableOn, hn.injOn, fun z hz => ⟨z, hz, rfl⟩⟩
    rw [rest_chg gamma0 hCB hAA, rest_add hAA, rest_reg hAA (loc_cont (fromC_cont (A := points (ballW c R)) (kk ω))),
      ← rest_restrictTo hBU, chg_rest gamma0 (conf_mono hCB hAA) hBU] at h3
    rw [h3, e2, rest_restrictTo hAA, rest_restrictTo hAA, restrictTo_add]
    congr 1
    exact reg_congr fun w hw => cutF_eq hR _ (Metric.mem_ball.1 hw).le

end CriticalFK.P126
