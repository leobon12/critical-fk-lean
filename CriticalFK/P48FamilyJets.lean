import CriticalFK.P48SequenceCharts
import CriticalFK.P48ChartStretch

noncomputable section
open Set Filter Topology IGBlueprint
open scoped Classical OnePoint
namespace CriticalFK.P48
open ST2 S01 P10

structure SmoothMapFamily {A : Type*} [TopologicalSpace A] (f : A → Sphere → Sphere) : Prop where
  smooth : ∀ a, SmoothSphereMap (f a)
  continuous : Continuous (fun p : A × Sphere => f p.1 p.2)
  jet : ∀ i j : Bool, ∀ m : ℕ, ∀ p : A × ℂ, p.2 ∈ chartDomain (f p.1) i j →
    ContinuousAt (fun q : A × ℂ => iteratedFDeriv ℝ m (chartRead (f q.1) i j) q.2) p

theorem sequenceMap_family {f : ℕ → Sphere → Sphere} {g : Sphere → Sphere}
    (hf : ∀ n, SmoothSphereMap (f n)) (hg : SmoothSphereMap g)
    (hfg : SmoothMapConvergence f g) : SmoothMapFamily (sequenceMap f g) where
  smooth a := by induction a using OnePoint.rec with
    | infty => exact hg
    | coe n => exact hf n
  continuous := sequenceMap_continuous hf hg hfg
  jet i j m p hp := sequenceMap_chart_derivative hf hg hfg i j m p.1 p.2 hp

theorem firstJet_eq (φ : ℂ → ℂ) (z : ℂ) :
    continuousMultilinearCurryFin1 ℝ ℂ ℂ (iteratedFDeriv ℝ 1 φ z) = fderiv ℝ φ z := by
  ext v
  simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

def secondJet (J : ℂ [×2]→L[ℝ] ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℂ :=
  ((continuousMultilinearCurryFin1 ℝ ℂ ℂ : _ ≃L[ℝ] _).toContinuousLinearMap).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => ℂ) ℂ J)

theorem secondJet_continuous : Continuous secondJet := by
  unfold secondJet
  fun_prop

theorem secondJet_eq (φ : ℂ → ℂ) (z : ℂ) :
    secondJet (iteratedFDeriv ℝ 2 φ z) = fderiv ℝ (fderiv ℝ φ) z := by
  ext v w
  simp [secondJet, continuousMultilinearCurryFin1_apply, iteratedFDeriv_two_apply]

theorem SmoothMapFamily.chart_domain_open {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool) :
    IsOpen {p : A × ℂ | p.2 ∈ chartDomain (f p.1) i j} :=
  isOpen_ne_fun (hf.continuous.comp (continuous_fst.prodMk ((chartPoint_continuous i).comp continuous_snd)))
    continuous_const

theorem SmoothMapFamily.chart_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool)
    {p : A × ℂ} (hp : p.2 ∈ chartDomain (f p.1) i j) :
    ContinuousAt (fun q : A × ℂ => chartRead (f q.1) i j q.2) p :=
  (continuousMultilinearCurryFin0 ℝ ℂ ℂ).continuous.continuousAt.comp (hf.jet i j 0 p hp)

theorem SmoothMapFamily.chart_fderiv_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool)
    {p : A × ℂ} (hp : p.2 ∈ chartDomain (f p.1) i j) :
    ContinuousAt (fun q : A × ℂ => fderiv ℝ (chartRead (f q.1) i j) q.2) p := by
  have h := (continuousMultilinearCurryFin1 ℝ ℂ ℂ).continuous.continuousAt.comp (hf.jet i j 1 p hp)
  simpa only [Function.comp_def, firstJet_eq] using h

theorem SmoothMapFamily.chart_fderiv_fderiv_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool)
    {p : A × ℂ} (hp : p.2 ∈ chartDomain (f p.1) i j) :
    ContinuousAt (fun q : A × ℂ => fderiv ℝ (fderiv ℝ (chartRead (f q.1) i j)) q.2) p := by
  have h := secondJet_continuous.continuousAt.comp (hf.jet i j 2 p hp)
  simpa only [Function.comp_def, secondJet_eq] using h

def jacobianExpression (p : ℂ × ℂ × (ℂ →L[ℝ] ℂ)) : ℝ :=
  ground p.2.1 / ground p.1 * p.2.2.toLinearMap.det

theorem jacobianExpression_smooth : ContDiff ℝ (⊤ : ℕ∞) jacobianExpression := by
  have hg : ContDiff ℝ (⊤ : ℕ∞) ground := by
    unfold ground
    exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2)
      (fun z => by positivity)
  exact ((hg.comp contDiff_snd.fst).div (hg.comp contDiff_fst)
    (fun p => ne_of_gt (ground_pos p.1))).mul (AllChargeCovariance.contDiff_det.comp contDiff_snd.snd)

theorem chartJacobian_fderiv {f : Sphere → Sphere} (hf : SmoothSphereMap f)
    (i j : Bool) {z : ℂ} (hz : z ∈ chartDomain f i j) :
    fderiv ℝ (chartJacobian f i j) z =
      (fderiv ℝ jacobianExpression (z, chartRead f i j z, fderiv ℝ (chartRead f i j) z)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod
          ((fderiv ℝ (chartRead f i j) z).prod (fderiv ℝ (fderiv ℝ (chartRead f i j)) z))) := by
  have hφ := smoothMap_chartAt hf i j hz
  exact ((jacobianExpression_smooth.differentiable (by simp) _).hasFDerivAt.comp z
    ((hasFDerivAt_id z).prodMk ((hφ.differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hφ.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)).hasFDerivAt))).fderiv

theorem SmoothMapFamily.chartJacobian_fderiv_continuousAt {A : Type*} [TopologicalSpace A]
    {f : A → Sphere → Sphere} (hf : SmoothMapFamily f) (i j : Bool)
    {p : A × ℂ} (hp : p.2 ∈ chartDomain (f p.1) i j) :
    ContinuousAt (fun q : A × ℂ => fderiv ℝ (chartJacobian (f q.1) i j) q.2) p := by
  have h0 := hf.chart_continuousAt i j hp
  have h1 := hf.chart_fderiv_continuousAt i j hp
  have h2 := hf.chart_fderiv_fderiv_continuousAt i j hp
  have hc := (jacobianExpression_smooth.continuous_fderiv (by simp)).continuousAt.comp
    (continuousAt_snd.prodMk (h0.prodMk h1))
  have he : (fun q : A × ℂ => fderiv ℝ (chartJacobian (f q.1) i j) q.2) =ᶠ[𝓝 p]
      fun q => (fderiv ℝ jacobianExpression (q.2, chartRead (f q.1) i j q.2,
        fderiv ℝ (chartRead (f q.1) i j) q.2)).comp
        ((ContinuousLinearMap.id ℝ ℂ).prod ((fderiv ℝ (chartRead (f q.1) i j) q.2).prod
          (fderiv ℝ (fderiv ℝ (chartRead (f q.1) i j)) q.2))) := by
    filter_upwards [(hf.chart_domain_open i j).mem_nhds hp] with q hq
    exact chartJacobian_fderiv (hf.smooth q.1) i j hq
  have hd : ContinuousAt (fun q : A × ℂ =>
      (ContinuousLinearMap.id ℝ ℂ).prod ((fderiv ℝ (chartRead (f q.1) i j) q.2).prod
        (fderiv ℝ (fderiv ℝ (chartRead (f q.1) i j)) q.2))) p := by
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp
      (continuousAt_const.prodMk
        ((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt.comp (h1.prodMk h2)))
  exact (hc.clm_comp hd).congr_of_eventuallyEq he

end CriticalFK.P48
