import CriticalFK.P1139Fibre

/-! P1139: the geometric, height and marginal clauses on the conditional fibres of a wall, on both
sides: `Gap2_of : CriticalFK.P1086.Gap2`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint hiding Wall
open scoped Classical ENNReal
namespace CriticalFK.P1139
open S10 P202 P1086

theorem carpetKernel_markov (Q : Measure WallSample) (E : Set Wall) (s : Side)
    [IsFiniteMeasure (carpetJoint Q E s)] : IsMarkovKernel (carpetKernel Q E s) := by
  unfold carpetKernel; infer_instance

theorem measurable_fibreMap (W : Wall) (s : Side) : Measurable fun y : PlaneField × Layer =>
    (restrictField (sideWindow W s) y.1, y.2) :=
  ((Lib.N2_3R.measurable_restrictField (U := ⊤) le_top).comp measurable_fst).prodMk measurable_snd

theorem joint_fst {Q : Measure WallSample} {E : Set Wall} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) :
    (carpetJoint Q E s).fst = ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd := by
  rw [Measure.fst, carpetJoint, AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hm.restrict]
  rfl

/-- The kernel of the carpets disintegrates the wall and its lift. -/
theorem kernel_lift {Q : Measure WallSample} {E : Set Wall} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) [IsFiniteMeasure (carpetJoint Q E s)] :
    (((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map Prod.snd) ⊗ₘ ((carpetKernel Q E s).map Prod.fst) =
      ((wallCampbell Q).restrict (Prod.snd ⁻¹' E)).map fun x => (x.2, liftAtWall x.1.1 x.2) := by
  have := carpetKernel_markov Q E s
  rw [← joint_fst hm, Measure.compProd_map measurable_fst, carpetKernel_joint, carpetJoint,
    AEMeasurable.map_map_of_aemeasurable (measurable_id.prodMap measurable_fst).aemeasurable hm.restrict]
  rfl

/-- The facts on the layers pass to almost every fibre. -/
theorem ae_fibre {Q : Measure WallSample} {E : Set Wall} {s : Side}
    (hm : AEMeasurable (carpetReadout s) (wallCampbell Q)) [IsFiniteMeasure (carpetJoint Q E s)]
    (hf : wallCampbell Q (Prod.snd ⁻¹' E) < ∞)
    (h : ∀ᵐ x ∂wallCampbell Q, LayerFacts s x.2 (carpetLayer x s)) :
    ∀ᵐ W ∂(carpetJoint Q E s).fst, ∀ᵐ y ∂carpetFibre Q E s W, LayerFacts s W y.2 := by
  have := window_finite hf
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have := P223.layer_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  have hW (W : Wall) : StandardBorelSpace (Fld (sideWindow W s)) := LQGMetric.standardBorelSpace_distOn _
  have := carpetKernel_markov Q E s
  have hr := hm.restrict (s := Prod.snd ⁻¹' E)
  have h1 : ∀ᵐ z ∂carpetJoint Q E s, LayerFacts s z.1 z.2.2 := by
    rw [carpetJoint, Measure.map_congr hr.ae_eq_mk]
    refine ThickPoints.Ha.ae_map_of_ae hr.measurable_mk ?_
    filter_upwards [hr.ae_eq_mk, ae_restrict_of_ae h] with x hx hL
    rw [← hx]; exact hL
  rw [← carpetKernel_joint Q E s] at h1
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with W h2
  exact ThickPoints.Ha.ae_map_of_ae (measurable_fibreMap W s) h2

/-- **Gap2 of P1086.** -/
theorem Gap2_of : CriticalFK.P1086.Gap2 := by
  intro p Q h hm E hE hf s
  let := carpetJoint_finite hf s
  have hL : AEMeasurable (fun x : PalmSample => (x.2, liftAtWall x.1.1 x.2)) (wallCampbell Q) :=
    (measurable_id.prodMap measurable_fst).comp_aemeasurable (hm s)
  have hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid := by
    refine (P208.ae_wallCampbell_iff Q _).2 ?_
    filter_upwards [h.geometry.valid] with x hx W hW
    exact (hx.1 W hW).1
  have hp : ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace :=
    (P208.ae_wallCampbell_iff Q _).2 h.geometry.avoids_pole
  have hgeo : ∀ᵐ x ∂wallCampbell Q, LayerFacts s x.2 (carpetLayer x s) := by
    refine (P208.ae_wallCampbell_iff Q _).2 ?_
    filter_upwards [ae_sph1 h hL] with x H W hW
    exact H.layerFacts hW s
  have := carpetKernel_markov Q E s
  have : IsMarkovKernel ((carpetKernel Q E s).map Prod.fst) := Kernel.IsMarkovKernel.map _ measurable_fst
  have hside := side_law hv hL h.gaussian hE hf (kernel_lift (hm s)) hp
  rw [← joint_fst (hm s)] at hside
  filter_upwards [hside, ae_fibre (hm s) hf hgeo] with W hW hA
  refine ⟨hW.1, hW.2.1, ?_, ?_, hA⟩
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_fibreMap W s).aemeasurable).2 inferInstance
  · rw [← hW.2.2 s, Kernel.map_apply _ measurable_fst, carpetFibre,
      Measure.map_map measurable_fst (measurable_fibreMap W s),
      Measure.map_map (Lib.N2_3R.measurable_restrictField (U := ⊤) le_top) measurable_fst]
    rfl

end CriticalFK.P1139

#print axioms CriticalFK.P1139.Gap2_of
