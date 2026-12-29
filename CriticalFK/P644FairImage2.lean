import CriticalFK.P644FairImage
import CriticalFK.P203Campbell

/-! P644, fifth part: the image of a preliminary coupling under a symmetry is a preliminary coupling with the
same law of the loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open IGBlueprint hiding Wall
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P644.Fair
open S10

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel
local instance : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
local instance : Nonempty AuxiliaryField := ⟨reduceField commonPeriod 0⟩
local instance : MeasurableEq S10.Wall := P204.wall_measurableEq

theorem ae_system {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂wallCampbell Q, ValidSystem p x.1.2 ∧ Occurs x.1.2 x.2 :=
  P1013.ae_wallCampbell_iff.2 (hQ.2.2.1.mono fun _ hx _ hW => ⟨hx.1, hW⟩)

namespace Sym
variable (Y : Sym)

theorem sigma_image {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    SigmaFinite (((wallCampbell Q).map Y.G).map Prod.snd) := by
  have hσ : SigmaFinite (wallCampbell Q) := hQ.2.2.2.2.2.1
  have e : ((wallCampbell Q).map Y.G).map Prod.snd = ((wallCampbell Q).map Prod.snd).map Y.T := by
    rw [Measure.map_map measurable_snd Y.measurable_G, Measure.map_map Y.mT measurable_snd]; rfl
  rw [e]
  have hν : SigmaFinite ((wallCampbell Q).map Prod.snd) := hQ.2.2.2.2.2.2.2.2.2
  set ν := (wallCampbell Q).map Prod.snd
  set V : Set Wall := {W | W.Valid ∧ 0 ≤ W.level ∧ W.level < 4} with hV
  have h0 : ∀ᵐ W ∂ν, W ∈ V := P202.ae_map_of measurable_snd
    ((ae_system hQ).mono fun x hx => ⟨(hx.1.1 _ hx.2).1, (hx.1.1 _ hx.2).2.2⟩)
  refine P204.sigmaFinite_map_of_ae_cover ν Y.mT (fun n => Y.T '' (V ∩ spanningSets ν n)) (fun n => ?_) ?_
  · have h1 : Y.T ⁻¹' (Y.T '' (V ∩ spanningSets ν n)) ⊆ spanningSets ν n ∪ Vᶜ := by
      rintro W ⟨X, hX, he⟩
      by_cases hW : W ∈ V
      · exact Or.inl (Y.inj hX.1 hW he ▸ hX.2)
      · exact Or.inr hW
    refine (measure_mono h1).trans_lt ((measure_union_le _ _).trans_lt ?_)
    rw [show ν Vᶜ = 0 from h0, add_zero]
    exact measure_spanningSets_lt_top _ n
  · filter_upwards [h0] with W hW
    obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets ν).symm ▸ mem_univ W)
    exact ⟨n, W, ⟨hW, hn⟩, rfl⟩

/-- The two carpet clauses and the lifts. -/
theorem palm_image (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    SidePalmPrescription (Q.map Y.F) := by
  have hP : IsProbabilityMeasure Q := hQ.1
  have hσ : SigmaFinite (wallCampbell Q) := hQ.2.2.2.2.2.1
  have hP' : IsProbabilityMeasure (Q.map Y.F) := (Measure.isProbabilityMeasure_map_iff Y.measurable_F.aemeasurable).2 inferInstance
  have hv : ∀ᵐ x ∂Q.map Y.F, ValidSystem p x.2 :=
    P202.ae_map_of Y.measurable_F (hQ.2.2.1.mono fun x hx => Y.validSystem hx.1)
  have hs := P203.wallCampbell_sigmaFinite hv
  unfold SidePalmPrescription
  refine ⟨hs, ?_⟩
  rw [Y.campbell]
  refine ⟨P202.ae_map_of Y.measurable_G ?_, Y.gauss_image hQ, P202.ae_map_of Y.measurable_G ?_, Y.sigma_image hQ⟩
  · filter_upwards [P1013.ae_counted_valid hQ, hQ.2.2.2.2.2.2.1] with x h1 h2
    have h3 : liftAtWall (Y.G x).1.1 (Y.G x).2 = _ := Y.lift_eq h1 h2
    rw [h3]
    exact Y.lift_spec h1 h2
  · filter_upwards [Y.ae_layer hC hQ .left, Y.ae_layer hC hQ .right, ae_system hQ, hQ.2.2.2.2.2.2.2.2.1]
      with x hl hr h1 h2 s
    have h3 : (sideLayer (Y.G x) s).trace = (sideLayer x (Y.π s)).trace := by cases s; exacts [hl, hr]
    have hS : ∀ W, Occurs x.1.2 W → W.Valid := fun W hW => (h1.1.1 W hW).1
    rw [h3, h2]
    exact congrArg (· \ {pole}) (Y.carpet hS (hS _ h1.2) s).symm

theorem unmarked_F (x : WallSample) : unmarked (Y.F x).2 = unmarked x.2 := Y.unmarked_sys x.2

theorem loops_image {Q : Measure WallSample} (hm : Measurable fun x : WallSample => unmarked x.2) :
    (Q.map Y.F).map (fun x => unmarked x.2) = Q.map fun x => unmarked x.2 := by
  rw [Measure.map_map hm Y.measurable_F]
  exact congrArg (fun q => Q.map q) (funext Y.unmarked_F)

/-- **The image of a preliminary coupling.** -/
theorem image (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample} (hQ : PreliminaryCoupling p Q) :
    PreliminaryCoupling p (Q.map Y.F) := by
  have hP : IsProbabilityMeasure Q := hQ.1
  refine ⟨(Measure.isProbabilityMeasure_map_iff Y.measurable_F.aemeasurable).2 inferInstance, ?_,
    P202.ae_map_of Y.measurable_F ?_, hQ.2.2.2.1, ?_, Y.palm_image hC hQ⟩
  · have e : (Q.map Y.F).map Prod.fst = (Q.map Prod.fst).map (act Y.e Y.c₀) := by
      rw [Measure.map_map measurable_fst Y.measurable_F, Measure.map_map (measurable_act _ _) measurable_fst]; rfl
    rw [e, hQ.2.1, act_law Y.he]
  · filter_upwards [hQ.2.2.1] with x hx
    refine ⟨Y.validSystem hx.1, ?_⟩
    rw [Y.unmarked_F]
    show Enumerates (Y.sys x.2) _
    rw [Y.enumerates]; exact hx.2
  · obtain ⟨ν, h1, h2⟩ := hQ.2.2.2.2.1
    exact ⟨ν, h1, (Y.loops_image hQ.2.2.2.1).trans h2⟩

end Sym
end CriticalFK.P644.Fair
