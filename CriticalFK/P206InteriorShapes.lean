import CriticalFK.P206LocalShapes
import CriticalFK.P206PlaneProjection
import CriticalFK.P206IndependentTilt
import IGBlueprint.Lib.N27_3_FieldTransfer

/-! Deterministic interior projections under both localized observation
intensities. This is the Markov step before domain exhaustion. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 LQGMetric InteractingSLE.GFF Lib

theorem restrictField_zero_of_larger {U V : Window} (hVU : V ≤ U)
    {N : PlaneField} (hN : restrictField U N = 0) : restrictField V N = 0 := by
  rw [← N27_3.restrictField_restrict hVU le_top N, hN]
  apply N25_2Pin.fld_ext
  intro φ
  rw [N2_3R.restrictField_apply hVU]
  rfl

/-- The interior Dirichlet noise remains independent of the quotient
remainder and both shapes. The observation kernels may have infinite mass. -/
theorem local_shape_projection (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    (U V : Window) (hU : ZBAdmissible U) (hV : (points V).Nonempty)
    (hVU : V ≤ outsideOpens U ⊤)
    (E : Set S10.Wall) (F : Set ArcData) (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hEV : ∀ W ∈ E, W.loop.trace ⊆ onSphere V)
    (hFV : ∀ a ∈ F, a.arc.trace ⊆ onSphere V) :
    ∃ G : PlaneField → PlaneField, ∃ θ : Kernel AuxiliaryField (S10.Wall × ArcData),
      Measurable G ∧ IsSFiniteKernel θ ∧
      (∀ T c, G (shift T c) = G T) ∧
      IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw ∧
      (∀ᵐ J ∂auxiliaryLaw, restrictField V (G J.rep) = 0) ∧
      (∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - G J.rep) (points U)) ∧
      let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
      (auxiliaryLaw.compProd
        (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF))).map
        (fun x => ((R x.1, x.2), G x.1.rep)) =
      ((auxiliaryLaw.map R).compProd θ).prod
        (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep)) := by
  obtain ⟨G, hG, hshift, hzero, hind, hout, hharm⟩ := auxiliary_markov_projection U hU
  obtain ⟨κ, η, hκ, hη, he, hf⟩ :=
    local_shape_intensities hB hL p q B hball V hV E F hE hF hEV hFV
  let := hκ
  let := hη
  let := (hB p).2.2.2.1.1
  let := (hL q B hball).2.1.1
  let R := fun J : AuxiliaryField => reduceField commonPeriod (J.rep - G J.rep)
  have hm : Measurable (fun J : AuxiliaryField => J.rep - G J.rep) :=
    measurable_distOn_iff.mpr fun φ =>
      ((measurable_distOn_apply φ).comp (N21_2Fin.measurable_rep commonPeriod_pos)).sub
        ((measurable_distOn_apply φ).comp (hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)))
  have hR : Measurable R := (N21_2Fin.measurable_reduce commonPeriod).comp hm
  have hN : Measurable (fun J : AuxiliaryField => G J.rep) :=
    hG.comp (N21_2Fin.measurable_rep commonPeriod_pos)
  have hvanish : ∀ᵐ J ∂auxiliaryLaw, restrictField V (G J.rep) = 0 := by
    filter_upwards [hout] with J hJ
    apply restrictField_zero_of_larger hVU
    rwa [N25_2.restrictField_eq (show outsideOpens U ⊤ ≤ ⊤ from le_top)]
  have hlocal : ∀ᵐ J ∂auxiliaryLaw, localField V (R J) = localField V J :=
    hvanish.mono fun J hJ => localField_remove_zero V J (G J.rep) hJ
  let θ := (κ.prod η).comap (localField V) (P200.Aux.measurable_part V)
  refine ⟨G, θ, hG, inferInstance, hshift, hzero, hvanish, hharm, ?_⟩
  apply independent_intensity_joint auxiliaryLaw R hR _ hN
    (auxiliaryLaw.map (fun J : AuxiliaryField => G J.rep))
    (hind.symm.map_prod_eq_prod_map_map hR.aemeasurable hN.aemeasurable)
  filter_upwards [he, hf, hlocal] with J hJ hJ' hloc
  change (((loopIntensity p).restrict hE).prod ((arcIntensity q B).restrict hF)) J =
    (κ.prod η) (localField V (R J))
  rw [Kernel.prod_apply, Kernel.prod_apply, hJ, hJ', hloc]

end CriticalFK.P206
