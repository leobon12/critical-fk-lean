import CriticalFK.P208CapLimit

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P208
open S10

/-- The exterior estimate on every finite expected-count shape window.
Only the observation law is localized: there is no wall selector here. -/
theorem finite_window_exterior_bound (hb : S10.U6_1b) (hl : S10.L6_2) (p : Bool)
    {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    {E : Set Wall} (hE : MeasurableSet E)
    (hEU : ∀ W ∈ E, W.loop.trace ⊆ onSphere U)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity p).restrict hE))]
    {F : AuxiliaryField × Wall → ℂ}
    (hF : AEStronglyMeasurable F (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)))
    {C : ℝ} (hC : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity p).restrict hE), ‖F x‖ ≤ C)
    {G : Set (AuxiliaryField × Wall)}
    (hG : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity p).restrict hE), x ∈ G)
    (hloc : ∀ W ∈ E, ∀ J J', (J, W) ∈ G → (J', W) ∈ G → W.Valid →
      LiftAtWall J W (liftAtWall J W) → LiftAtWall J' W (liftAtWall J' W) →
      localField U J = localField U J' → F (J, W) = F (J', W))
    (φ : PlaneTest) :
    ‖∫ x, F x * cis (liftAtWall x.1 x.2 φ) ∂auxiliaryLaw.compProd
      ((loopIntensity p).restrict hE)‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂auxiliaryLaw.compProd
        ((loopIntensity p).restrict hE) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let κ := (loopIntensity p).restrict hE
  let μ := auxiliaryLaw.compProd κ
  have hac : μ ≪ auxiliaryLaw.compProd (loopIntensity p) := by
    apply Measure.AbsolutelyContinuous.compProd_right
    exact ae_of_all _ fun _ => Measure.restrict_le_self.absolutelyContinuous
  have hZ : AEStronglyMeasurable (fun x : AuxiliaryField × Wall =>
      cis (liftAtWall x.1 x.2 φ)) μ :=
    (P209.measurable_cis.comp_aemeasurable
      ((GFFInv.measurable_pair φ).comp_aemeasurable
        ((loop_intensity_lift_aem hb p).mono_ac hac))).aestronglyMeasurable
  have hFI : Integrable F μ := Integrable.of_bound hF C hC
  have hFZ : Integrable (fun x => F x * cis (liftAtWall x.1 x.2 φ)) μ :=
    Integrable.of_bound (hF.mul hZ) C (hC.mono fun x hx => by
      rwa [norm_mul, P209.norm_cis, mul_one])
  have h1 := (integral_capKernel_tendsto auxiliaryLaw κ hFZ).norm
  have h2 := (integral_capKernel_tendsto auxiliaryLaw κ hFI.norm).const_mul
    (Real.exp (-(P209.cutVar B φ) / 2))
  apply le_of_tendsto_of_tendsto h1 h2
  apply Eventually.of_forall
  intro n
  have hn : auxiliaryLaw.compProd (capKernel κ n) ≪ μ := by
    rw [compProd_capKernel]
    exact Measure.restrict_le_self.absolutelyContinuous
  exact loop_exterior_bound hb hl p hB hBU hU hE hEU n
    (hF.mono_ac hn) (hn.ae_le hC) (hn.ae_le hG) hloc φ

end CriticalFK.P208
