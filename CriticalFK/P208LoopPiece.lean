import CriticalFK.P208UncappedBound
import CriticalFK.P209Names

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P208
open S10

theorem compProd_restrict_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [SFinite μ] (κ : Kernel X Y) [IsSFiniteKernel κ]
    {E : Set Y} (hE : MeasurableSet E) :
    μ.compProd (κ.restrict hE) = (μ.compProd κ).restrict (Prod.snd ⁻¹' E) := by
  ext A hA
  rw [Measure.restrict_apply hA, Measure.compProd_apply hA,
    Measure.compProd_apply (hA.inter (measurable_snd hE))]
  apply lintegral_congr
  intro x
  rw [Kernel.restrict_apply, Measure.restrict_apply (hA.preimage measurable_prodMk_left)]
  rfl

/-- The compact estimate for one measurable piece of a finite counted
window. The tested piece itself puts the observed loop in the collar. -/
theorem loop_piece_exterior_bound (hb : S10.U6_1b) (hl : S10.L6_2) (p : Bool)
    {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    {E : Set Wall} (hE : MeasurableSet E)
    [IsFiniteMeasure (auxiliaryLaw.compProd ((loopIntensity p).restrict hE))]
    {S G : Set (AuxiliaryField × Wall)}
    (hS : NullMeasurableSet S (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)))
    (hin : ∀ x ∈ S, x.2.loop.trace ⊆ onSphere U)
    {F : AuxiliaryField × Wall → ℂ}
    (hF : AEStronglyMeasurable F (auxiliaryLaw.compProd ((loopIntensity p).restrict hE)))
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, ‖F x‖ ≤ C)
    (hG : ∀ᵐ x ∂auxiliaryLaw.compProd ((loopIntensity p).restrict hE), x ∈ G)
    (hstay : ∀ W ∈ E, ∀ J J', (J, W) ∈ G → (J', W) ∈ G → W.Valid →
      LiftAtWall J W (liftAtWall J W) → LiftAtWall J' W (liftAtWall J' W) →
      localField U J = localField U J' → (J, W) ∈ S →
        (J', W) ∈ S ∧ F (J, W) = F (J', W))
    (φ : PlaneTest) :
    ‖∫ x in S, F x * cis (liftAtWall x.1 x.2 φ) ∂auxiliaryLaw.compProd
      ((loopIntensity p).restrict hE)‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x in S, ‖F x‖ ∂auxiliaryLaw.compProd
        ((loopIntensity p).restrict hE) := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let μ := auxiliaryLaw.compProd ((loopIntensity p).restrict hE)
  let D : Set Wall := {W | W.loop.trace ⊆ onSphere U}
  have hD : MeasurableSet D := P209.measurableSet_inside U
  let ν := auxiliaryLaw.compProd ((loopIntensity p).restrict (hD.inter hE))
  have he : ν = μ.restrict (Prod.snd ⁻¹' D) := by
    have hk : ((loopIntensity p).restrict hE).restrict hD =
        (loopIntensity p).restrict (hD.inter hE) := by
      ext J A hA
      simp only [Kernel.restrict_apply, Measure.restrict_restrict hD]
    rw [← compProd_restrict_right auxiliaryLaw ((loopIntensity p).restrict hE) hD, hk]
  have hac : ν ≪ μ := by rw [he]; exact Measure.restrict_le_self.absolutelyContinuous
  have : IsFiniteMeasure ν := by rw [he]; infer_instance
  have hSν : NullMeasurableSet S ν := hS.mono_ac hac
  have hres : ν.restrict S = μ.restrict S := by
    rw [he, Measure.restrict_restrict₀ (by rwa [← he]),
      inter_eq_left.mpr (show S ⊆ Prod.snd ⁻¹' D from hin)]
  have hf : AEStronglyMeasurable (S.indicator F) ν :=
    (hF.mono_ac hac).indicator₀ hSν
  have key := finite_window_exterior_bound hb hl p hB hBU hU (hD.inter hE)
    (fun W hW => hW.1) hf
    (ae_of_all _ fun x => (norm_indicator_le_norm_self _ _).trans (hC x))
    (hac.ae_le hG) (fun W hW J J' hJ hJ' hv hL hL' hlocal => by
      by_cases hs : (J, W) ∈ S
      · obtain ⟨hs', hf'⟩ := hstay W hW.2 J J' hJ hJ' hv hL hL' hlocal hs
        rw [indicator_of_mem hs, indicator_of_mem hs']
        exact hf'
      · have hs' : (J', W) ∉ S := fun hs' => hs
          (hstay W hW.2 J' J hJ' hJ hv hL' hL hlocal.symm hs').1
        rw [indicator_of_notMem hs, indicator_of_notMem hs']) φ
  have e1 : (fun x => S.indicator F x * cis (liftAtWall x.1 x.2 φ)) =
      S.indicator (fun x => F x * cis (liftAtWall x.1 x.2 φ)) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have e2 : (fun x => ‖S.indicator F x‖) = S.indicator (fun x => ‖F x‖) := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  change ‖∫ x, S.indicator F x * cis (liftAtWall x.1 x.2 φ) ∂ν‖ ≤
    Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖S.indicator F x‖ ∂ν at key
  rw [e1, e2, integral_indicator₀ hSν, integral_indicator₀ hSν, hres] at key
  exact key

end CriticalFK.P208
