import CriticalFK.P206ArcRecovery
import CriticalFK.P204Regularity

/-! The phase decoder expressed in the quotient remainder of the actual
auxiliary field, ready for the conditionally independent product law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
namespace CriticalFK.P206
open S10 Lib

theorem arcCampbell_base_ae (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    {P : AuxiliaryField → Prop} (hPm : MeasurableSet {J | P J})
    (hP : ∀ᵐ J ∂auxiliaryLaw, P J) :
    ∀ᵐ x ∂arcCampbell p B, P x.1.1.1 := by
  let := (hL p B hball).2.2.2.1.1
  have h := Measure.ae_compProd_of_ae_fst (markedArcIntensity p B) hPm hP
  rw [(hL p B hball).2.2.2.1.2] at h
  exact ae_of_ae_map
    (measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)).aemeasurable h

theorem arc_projection_eq (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (G : PlaneField → PlaneField) (hshift : ∀ T c, G (shift T c) = G T) :
    ∀ᵐ x ∂arcCampbell p B,
      G (liftAtWall x.1.1.1 x.1.2) = G x.1.1.1.rep ∧
      reduceField commonPeriod (liftAtWall x.1.1.1 x.1.2 - G (liftAtWall x.1.1.1 x.1.2)) =
        reduceField commonPeriod (x.1.1.1.rep - G x.1.1.1.rep) := by
  have hlift := P204.arcCampbell_ae_of_wallCampbell (hL p B hball).1.1
    (hB p).1.2.2.2.2.2.2.1
  filter_upwards [hlift] with x hx
  obtain ⟨k, hk⟩ := P205.lift_eq hx.1
  have he : G (liftAtWall x.1.1.1 x.1.2) = G x.1.1.1.rep := by rw [hk, hshift]
  refine ⟨he, ?_⟩
  rw [he]
  exact realLift_sub hx.1 _

theorem arc_remainder_decoder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p : Bool) (B : Window) (hball : CoordinateBall B)
    (O : Window) (E : Set ArcData) (hE : MeasurableSet E)
    (hEO : ∀ a ∈ E, a.arc.trace ⊆ onSphere O)
    (G : PlaneField → PlaneField) (hG : Measurable G)
    (hshift : ∀ T c, G (shift T c) = G T)
    (hzero : ∀ᵐ J ∂auxiliaryLaw, restrictField O (G J.rep) = 0) :
    ∃ D : ArcData × AuxiliaryField → PlaneField, Measurable D ∧
      ∀ᵐ x ∂(arcCampbell p B).restrict (Prod.snd ⁻¹' E),
        D (x.2, reduceField commonPeriod (x.1.1.1.rep - G x.1.1.1.rep)) =
          liftAtWall x.1.1.1 x.1.2 - G x.1.1.1.rep := by
  have he := arc_projection_eq hB hL p B hball G hshift
  have hz := arcCampbell_base_ae hL p B hball
    (measurableSet_eq_fun ((N25_2.measurable_restrictField le_top).comp
      (hG.comp (N21_2Fin.measurable_rep commonPeriod_pos))) measurable_const) hzero
  have hz' : ∀ᵐ x ∂(arcCampbell p B).restrict (Prod.snd ⁻¹' E),
      restrictField O (G (liftAtWall x.1.1.1 x.1.2)) = 0 := by
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_of_ae he] with x hx hxe
    rwa [hxe.1]
  obtain ⟨_, D, hD, hDe⟩ := arc_remainder_recovers hB hL p B hball O E hE hEO G hG hz'
  refine ⟨D, hD, ?_⟩
  filter_upwards [hDe, ae_restrict_of_ae he] with x hx hxe
  rw [hxe.2, hxe.1] at hx
  exact hx

end CriticalFK.P206
