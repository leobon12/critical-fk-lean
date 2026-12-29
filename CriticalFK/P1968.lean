import CriticalFK.P1968Read
import CriticalFK.P1968Laws

/-! P1968: **laws of the scene** (`P1942.Gap6`). The turn: the label u is uniform and neither the density nor the kernels read it (`spin_cast`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1968
open ST3 S08 S48 P495 I01 P1637 P1699 P1816 P1942
open S10 (AuxiliaryField)

/-- **The law of the casts does not change when the label u is moved.** -/
theorem spin_cast {J : Measure CutRecord} [SFinite J] (hq : IsProbabilityMeasure (castLaw J)) (t : ℝ) :
    MeasurePreserving (spin t) (castLaw J) (castLaw J) := by
  have := seen_markov hq
  have := P1361.mixedLength_prob
  have h1 : MeasurePreserving (shiftU t) (J.prod P494.unif) (J.prod P494.unif) := (MeasurePreserving.id J).prod (unif_shift t)
  have h2 : MeasurePreserving (shiftU t) (P1942.rho J) (P1942.rho J) := push_density h1 dens_measurable' fun _ => rfl
  have h3 := push h2 (κ := redMarks.comap (fun x : CutRecord × ℝ => x.1.1) (by fun_prop)) fun _ => rfl
  have h4 := push h3 (κ := P782.palmMarks.comap (fun a : Draw => a.1.1.1) (by fun_prop)) fun _ => rfl
  have h5 := h4.prod (MeasurePreserving.id mixedLength)
  exact push (μ := preLaw J) h5 (κ := P1853.seenKernel.comap (fun v => markedTarget (faceAt v).1 (faceAt v).2)
    (P705.markedTarget_measurable.comp faceAt_measurable)) fun _ => rfl

/-- **Laws of the scene.** -/
theorem Gap6_of (hh : CriticalFK.S10.U6_1h) : CriticalFK.P1942.Gap6 := by
  intro J F hJ hF hc
  have sJ := hJ.sigma
  have pc := hc.prob
  have hv : ∀ᵐ r ∂J, 0 < r.2.1.1.1 := hJ.good.mono fun r hr => hr.2.valid.1.1
  have hp : (P1942.rho J).map diskPair = twoDisks := (P1816.reweighted hJ.pairs hv).2.1
  have mG := scene_measurable hh hF.meas
  have mg : ∀ b, Measurable fun S : P1854.Scene => S.germ b := fun b => (measurable_pi_apply b).comp measurable_snd.snd.fst
  have m1 : Measurable fun S : P1854.Scene => (S.face,S.field) := measurable_fst.fst.prodMk measurable_fst.snd.fst
  have mf : Measurable P1854.Scene.face := measurable_fst.fst
  have md : Measurable fun (S : P1854.Scene) (b : Bool) => (S.germ b).1 := measurable_pi_iff.2 fun b => (mg b).fst
  have m2 : Measurable fun S : P1854.Scene => (S.len,fun b => (S.germ b).1) := measurable_snd.fst.prodMk md
  have m3 : Measurable fun S : P1854.Scene => (S.len,(fun b => (S.germ b).1),S.side) := measurable_snd.fst.prodMk (md.prodMk measurable_snd.snd.snd)
  have m4 : Measurable fun S : P1854.Scene => ((S.len,(fun b => (S.germ b).1),S.side),fun b => (S.germ b).2) :=
    m3.prodMk (measurable_pi_iff.2 fun b => (mg b).snd)
  have pΛ : IsProbabilityMeasure ((castLaw J).map (sceneOf F)) := (Measure.isProbabilityMeasure_map_iff mG.aemeasurable).2 pc
  refine ⟨mG.aemeasurable, pΛ, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map m1 mG, Measure.map_map mf mG]
    exact field_cast hc
  · rw [Measure.map_map m2 mG]
    exact disks_cast pc hp
  · rw [Measure.map_map m4 mG, Measure.map_map m3 mG]
    exact free_cast hF.meas hc
  · have hl : ∀ᵐ y ∂castLaw J, 0 < y.1.1.1.1.1.2.1.1.1 := by
      have a1 : ∀ᵐ x ∂J ⊗ₘ freeMarks, 0 < x.1.2.1.1.1 := by
        have : IsMarkovKernel freeMarks := by unfold freeMarks; infer_instance
        refine ae_of_ae_map (f := Prod.fst) (p := fun r : CutRecord => 0 < r.2.1.1.1) measurable_fst.aemeasurable ?_
        rw [show (J ⊗ₘ freeMarks).map Prod.fst = J from Measure.fst_compProd _ _]
        exact hv
      exact ae_of_ae_map (f := fun y : Cast => (y.1.1.1.1.1,y.1.1.2)) (by fun_prop) (hc.records.ae_le a1)
    have hturn : ∀ t, ((castLaw J).map (sceneOf F)).map (fun S => S.turn t) = (castLaw J).map (sceneOf F) := fun t => by
      have mt : Measurable fun S : P1854.Scene => S.turn t := P1854.turn_meas.fst.comp (measurable_id.prodMk measurable_const)
      have hs := spin_cast pc t
      rw [Measure.map_map mt mG]
      conv_rhs => rw [← hs.map_eq, Measure.map_map mG hs.measurable]
      refine Measure.map_congr ?_
      filter_upwards [hl, circle_cast pc hp] with y h1 h2
      exact (scene_spin F h1 h2 t).symm
    have h := (MeasurePreserving.id P1854.unif).skew_product (g := fun t (S : P1854.Scene) => S.turn t)
      (P1854.turn_meas.fst.comp measurable_swap) (ae_of_all _ hturn)
    have e := h.map_eq
    have mT := P1854.turn_meas
    rw [← Measure.prod_swap, Measure.map_map mT measurable_swap]
    conv_rhs => rw [← e, Measure.map_map measurable_swap h.measurable]
    rfl

end CriticalFK.P1968
#print axioms CriticalFK.P1968.Gap6_of
