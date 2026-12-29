import CriticalFK.P54SphereReader
import CriticalFK.P40CircleVersion
import CriticalFK.P42Multiplication
import CriticalFK.P47Probability
import CriticalFK.P53Circle

/-! Measurability and the full-radius derivative limit for the sampled sphere. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P54
open S01

theorem measurable_derivativeIntegral (ε : ℝ) (φ : C(ℂ, ℝ)) :
    Measurable (fun h : PlaneField => ∫ z : ℂ, φ z * ST2.derivativeDensity h ε z) := by
  have hc : Measurable (fun p : PlaneField × ℂ => LQGMetric.circleAvg p.1 ε p.2) :=
    LQGMetric.measurable_circleAvg.comp (f := fun p : PlaneField × ℂ => (p.1, ε, p.2))
      (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hm : Measurable (fun p : PlaneField × ℂ => φ p.2 * ST2.derivativeDensity p.1 ε p.2) := by
    unfold ST2.derivativeDensity
    exact (φ.continuous.measurable.comp measurable_snd).mul
      (((measurable_const.sub hc).mul_const _).mul ((hc.const_mul 2).exp))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_derivativeTest (ε : ℝ) (φ : C(ℂ, ℝ)) :
    Measurable (fun H : ST2.HMinusOne => ST2.derivativeTest H ε φ) :=
  (measurable_derivativeIntegral ε φ).comp (P11.measurable_localField 2)

theorem sphereTest_continuous (φ : C(ℂ, ℝ)) (hφ : HasCompactSupport φ) :
    Continuous (ST2.sphereTest φ) := by
  have he : ST2.sphereTest φ =ᶠ[𝓝 pole] fun _ => 0 := by
    have hK := hφ.image OnePoint.continuous_coe
    have h0 : pole ∉ pt '' tsupport φ := by simp [pt, pole]
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h0] with x hx
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change φ z = 0
      exact image_eq_zero_of_notMem_tsupport (fun h => hx ⟨z, h, rfl⟩)
  apply continuous_iff_continuousAt.mpr
  intro x
  induction x using OnePoint.rec with
  | infty => exact continuousAt_const.congr_of_eventuallyEq he
  | coe z => exact OnePoint.continuousAt_coe.mpr φ.continuous.continuousAt

theorem measurable_sphereArea_integral (φ : C(ℂ, ℝ)) (hφ : HasCompactSupport φ) :
    Measurable (fun H : ST2.HMinusOne => ∫ x, ST2.sphereTest φ x ∂sphereArea H) := by
  let κ : Kernel ST2.HMinusOne ST2.Sphere := ⟨sphereArea, measurable_sphereArea⟩
  exact ((sphereTest_continuous φ hφ).measurable.stronglyMeasurable.integral_kernel
    (κ := κ)).measurable

theorem integral_puncturedArea (φ : C(ℂ, ℝ)) (hφ : HasCompactSupport φ) (H : ST2.HMinusOne) :
    (∫ x, ST2.sphereTest φ x ∂puncturedArea H) =
      ∫ z, φ z ∂criticalChaos (restrictField sampledPlaneWindow (ST2.localField 2 H)) := by
  exact integral_map P49.measurable_pt.aemeasurable
    (sphereTest_continuous φ hφ).measurable.aestronglyMeasurable

theorem avoidsMarks_testIn {φ : C(ℂ, ℝ)} (hφ : ST2.AvoidsMarks φ) :
    TestIn sampledPlaneWindow φ := by
  refine ⟨hφ.1, ?_⟩
  rw [sampledWindow_points]
  exact Set.disjoint_left.mp hφ.2

theorem derivativeTest_eventually_eq (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (φ : C(ℂ, ℝ)) (hφ : ST2.AvoidsMarks φ) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ST2.derivativeTest s.1 ε φ =
        derivativePair (restrictField sampledPlaneWindow (ST2.localField 2 s.1)) ε φ := by
  let F : ST2.State → PlaneField := fun s => ST2.localField 2 s.1
  have hm : Measurable F := (P11.measurable_localField 2).comp continuous_fst.measurable
  have hp : IsProbabilityMeasure ((ST2.Pcrit : Measure ST2.State).map F) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have hloc' : LocalAC sampledPlaneWindow
      (((ST2.Pcrit : Measure ST2.State).map F).map (restrictField sampledPlaneWindow)) := by
    rwa [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) hm]
  have h := ae_of_ae_map hm.aemeasurable
    (P40.CircleVersionBridge_of _ hp _ hloc')
  filter_upwards [h] with s hs
  obtain ⟨δ, hδ, he⟩ := hs (tsupport φ) hφ.1 (avoidsMarks_testIn hφ).2
  filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
  unfold ST2.derivativeTest ST2.derivativeDensity derivativePair
  apply integral_congr_ae
  exact ae_of_all _ fun z => by
    dsimp only
    dsimp only [F] at he
    by_cases hz : z ∈ tsupport φ
    · rw [he z hz ε hε]
      ring
    · rw [image_eq_zero_of_notMem_tsupport hz]
      ring

theorem inMeasure_congr_ae_eventually {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℝ → Ω → ℝ} {M : Ω → ℝ}
    (hm : ∀ ε, AEMeasurable (X ε) P) (HY : TendstoInMeasure P Y (𝓝[>] 0) M)
    (he : ∀ᵐ ω ∂P, ∀ᶠ ε in 𝓝[>] (0 : ℝ), X ε ω = Y ε ω) :
    TendstoInMeasure P X (𝓝[>] 0) M := by
  apply P42.inMeasure_of_subseq hm
  intro a ha
  obtain ⟨ns, hns, hn⟩ := (HY.comp ha).exists_seq_tendsto_ae
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hn, he] with ω hn he
  exact hn.congr' (((ha.comp hns.tendsto_atTop).eventually he).mono fun n hn => hn.symm)

theorem derivativeTest_convergence (h26 : S01.P2_6) (hends : S01.P2_6_ends)
    (h22 : S01.L2_2) (hc : S01.U2_5_DerivativeCylinder)
    (hloc : LocalAC sampledPlaneWindow sampledPlaneLaw)
    (φ : C(ℂ, ℝ)) (hφ : ST2.AvoidsMarks φ) :
    TendstoInMeasure (ST2.Pcrit : Measure ST2.State) (fun ε s => ST2.derivativeTest s.1 ε φ)
      (𝓝[>] (0 : ℝ)) (fun s => ∫ x, ST2.sphereTest φ x ∂sphereArea s.1) := by
  have hd := ((h22 _ _ sampledPlaneLaw_probability hloc).1.2.2.2.1 φ
    (avoidsMarks_testIn hφ)).2.2
  have hd' := (P47.inMeasure_map_iff (measurable_stateField sampledPlaneWindow).aemeasurable
    (fun ε => P53.measurable_derivativePair _ ε φ)
    (P47.measurable_integral_measure (P53.measurable_criticalChaos _) φ.continuous.measurable)).1 hd
  have hlim := inMeasure_congr_ae_eventually
    (fun ε => ((measurable_derivativeTest ε φ).comp continuous_fst.measurable).aemeasurable)
    hd' (derivativeTest_eventually_eq hloc φ hφ)
  apply TendstoInMeasure.congr (fun _ => Filter.EventuallyEq.rfl) _ hlim
  filter_upwards [sampled_goodChaos h22 hloc, puncturedArea_equals_nu h26 hends h22 hc] with s hg he
  rw [sphereArea_eq_punctured hg he, integral_puncturedArea φ hφ.1]

end CriticalFK.P54
