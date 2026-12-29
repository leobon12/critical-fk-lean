import CriticalFK.P206ArcDecoder
import IGBlueprint.Lib.N22_1FiberUniqueRead

/-! The real remainder at the outer wall has a Borel reader. The proof
uses uniqueness of the normalized lift, without assuming that the
pointwise epsilon selector is jointly measurable. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter IGBlueprint
namespace CriticalFK.P206
open S10 Lib

theorem recovers_of_ae_fiber_unique
    {Ω A Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace A] [MeasurableEq A]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [SFinite P] {R : Ω → A} {H : Ω → Y}
    (hR : AEMeasurable R P) (hH : AEMeasurable H P)
    {E : Set Ω} (hE : ∀ᵐ x ∂P, x ∈ E)
    (hu : ∀ x ∈ E, ∀ y ∈ E, R x = R y → H x = H y) :
    Recovers P R H := by
  let E' := {x | x ∈ E ∧ R x = hR.mk R x ∧ H x = hH.mk H x}
  have hE' : ∀ᵐ x ∂P.toFinite, x ∈ E' := by
    rw [ae_toFinite]
    exact hE.and (hR.ae_eq_mk.and hH.ae_eq_mk)
  obtain ⟨_, D, hD, he⟩ := N22_1.recovers_of_conull_fiber_unique
    (P := P.toFinite) hR.measurable_mk hH.measurable_mk hE'
    (fun x hx y hy hxy => hx.2.2.symm.trans
      ((hu x hx.1 y hy.1 (hx.2.1.trans (hxy.trans hy.2.1.symm))).trans hy.2.2))
  rw [ae_toFinite] at he
  refine ⟨hR, D, hD, ?_⟩
  filter_upwards [he, hR.ae_eq_mk, hH.ae_eq_mk] with x hx hr hh
  rwa [← hr, ← hh] at hx

theorem wallCampbell_base_ae (hB : S10.U6_1b) (p : Bool)
    {P : AuxiliaryField → Prop} (hPm : MeasurableSet {J | P J})
    (hP : ∀ᵐ J ∂auxiliaryLaw, P J) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), P x.1.1 := by
  let := (hB p).2.2.2.1.1
  have h := Measure.ae_compProd_of_ae_fst (loopIntensity p) hPm hP
  rw [(hB p).2.2.2.1.2] at h
  exact ae_of_ae_map (measurable_fst.fst.prodMk measurable_snd).aemeasurable h

theorem wall_remainder_decoder (hB : S10.U6_1b) (p : Bool)
    (O : Window) (E : Set S10.Wall) (hE : MeasurableSet E)
    (hEO : ∀ W ∈ E, W.loop.trace ⊆ onSphere O)
    (G : PlaneField → PlaneField) (hG : Measurable G)
    (hzero : ∀ᵐ J ∂auxiliaryLaw, restrictField O (G J.rep) = 0) :
    ∃ D : S10.Wall × AuxiliaryField → PlaneField, Measurable D ∧
      ∀ᵐ x ∂(wallCampbell (preliminaryLaw p)).restrict (Prod.snd ⁻¹' E),
        D (x.2, reduceField commonPeriod (x.1.1.rep - G x.1.1.rep)) =
          liftAtWall x.1.1 x.2 - G x.1.1.rep := by
  let := palm_standardBorel
  let := wall_standardBorel
  let := auxiliary_standardBorel
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : Nonempty PlaneField := ⟨0⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hB p).1.2.2.2.2.2.1
  let M := (wallCampbell (preliminaryLaw p)).restrict (Prod.snd ⁻¹' E)
  let R := fun x : PalmSample =>
    (x.2, reduceField commonPeriod (x.1.1.rep - G x.1.1.rep))
  let H := fun x : PalmSample => liftAtWall x.1.1 x.2 - G x.1.1.rep
  have hm : Measurable (fun x : PalmSample => x.1.1.rep) :=
    (N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_fst.fst
  have hR : Measurable R := measurable_snd.prodMk
    ((N21_2Fin.measurable_reduce commonPeriod).comp
      ((measurable_field_sub_map hG).comp hm))
  have hH : AEMeasurable H M := by
    have hsub : Measurable (fun x : PlaneField × PlaneField => x.1 - x.2) :=
      LQGMetric.measurable_distOn_iff.mpr fun φ =>
        ((LQGMetric.measurable_distOn_apply φ).comp measurable_fst).sub
          ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd)
    exact hsub.comp_aemeasurable
      ((P205.wall_lift_aem hB p).restrict.prodMk (hG.comp hm).aemeasurable)
  have hz := wallCampbell_base_ae hB p
    (measurableSet_eq_fun ((N25_2.measurable_restrictField le_top).comp
      (hG.comp (N21_2Fin.measurable_rep commonPeriod_pos))) measurable_const) hzero
  have hgood : ∀ᵐ x ∂M, x.2.Valid ∧ LiftAtWall (R x).2 x.2 (H x) := by
    filter_upwards [ae_restrict_of_ae (P204.wallCampbell_valid_of hB p),
      ae_restrict_of_ae (hB p).1.2.2.2.2.2.2.1, ae_restrict_of_ae hz,
      ae_restrict_mem (measurable_snd hE)] with x hx hl hn he
    exact ⟨hx, liftAtWall_sub_spec hx hl (hEO _ he) hn⟩
  obtain ⟨_, D, hD, he⟩ := recovers_of_ae_fiber_unique M hR.aemeasurable hH hgood
    (fun x hx y hy hxy => by
      have hw : x.2 = y.2 := congrArg Prod.fst hxy
      have hj : (R x).2 = (R y).2 := congrArg Prod.snd hxy
      apply liftAtWall_unique hx.1 hx.2
      rw [hw, hj]
      exact hy.2)
  exact ⟨D, hD, he⟩

end CriticalFK.P206
