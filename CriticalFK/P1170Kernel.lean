import CriticalFK.P1080Plan
import CriticalFK.P1089
import CriticalFK.P1125
import CriticalFK.P1126
import CriticalFK.P1127
import CriticalFK.P1143
import CriticalFK.P1144
import CriticalFK.P1145Main
import CriticalFK.P206RecordKernel
import Mathlib.Probability.Kernel.CompProdEqIff

/-! One conditional kernel of the whole marked sample, and the joint law of the
two side restrictions under almost every one of its values. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1170
open S10 P801 P1013

theorem fixedFresh (hF : S43.U6_1a) : FixedFresh :=
  P1078.Gap4_plan P1143.Gap1_of P1144.Gap2_of P1145.Gap3_of hF

/-- The finite-window two-side law, from the hierarchy and the side prescription. -/
theorem jointSideLaws (hF : S43.U6_1a) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q)
    (hH : ∀ᵐ x ∂Q, ∃ h : PlaneField, IsRealLift x.1 h ∧ SphericalHierarchy h x.2)
    {L : PalmSample → PlaneField} (hm : Measurable L)
    (he : ∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) : JointSideLaws Q L := by
  have hs := P1112.Gap1_of p Q hQ L hm he
  have hp := P1075.no_pole_of_neighbour hQ (P1089.has_neighbour hQ hH)
    (P1113.Gap2_of hF p Q hQ L hm he hs)
  intro B hB hfin
  obtain ⟨K, hK, hj, hk⟩ := hs B hB hfin
  refine ⟨K, hK, hj, ?_⟩
  have hp' : ∀ᵐ W ∂(wallWindow Q B).map Prod.snd, pole ∉ W.loop.trace :=
    (ae_map_iff measurable_snd.aemeasurable (P209.measurableSet_trace pole).compl).2
      (ae_restrict_of_ae hp)
  filter_upwards [hk, hp'] with W hw hpW
  exact ⟨hw.1, hpW, hw.2⟩

/-- The two-side law at one fixed wall. -/
def GoodWall (W : S10.Wall) (M : Measure PlaneField) : Prop :=
  W.Valid ∧ pole ∉ W.loop.trace ∧
    M.map (fun h => (restrictField (sideWindow W .left) h,
      restrictField (sideWindow W .right) h)) =
      (gffLaw (sideWindow W .left) (fun _ => W.datum .left)).prod
        (gffLaw (sideWindow W .right) (fun _ => W.datum .right))

/-- The finite-window kernels agree with the field image of one global kernel. -/
theorem ae_goodWall {Q : Measure WallSample} [SigmaFinite ((wallCampbell Q).map Prod.snd)]
    {L : PalmSample → PlaneField} (hL : Measurable L) (hJ : JointSideLaws Q L)
    (K : Kernel S10.Wall PalmSample) [IsMarkovKernel K]
    (hK : (wallCampbell Q).map (fun x => (x.2, x)) =
      ((wallCampbell Q).map Prod.snd).compProd K) :
    ∀ᵐ W ∂(wallCampbell Q).map Prod.snd, GoodWall W ((K W).map L) := by
  let := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  let ν := (wallCampbell Q).map Prod.snd
  have : IsMarkovKernel (K.map L) := Kernel.IsMarkovKernel.map K hL
  have hloc : ∀ n, ∀ᵐ W ∂ν.restrict (spanningSets ν n), GoodWall W ((K W).map L) := by
    intro n
    let B := spanningSets ν n
    have hB : MeasurableSet B := measurableSet_spanningSets ν n
    have hfin : wallCampbell Q (Prod.snd ⁻¹' B) < ∞ := by
      rw [← Measure.map_apply measurable_snd hB]
      exact measure_spanningSets_lt_top ν n
    obtain ⟨K', hK', hj, hg⟩ := hJ B hB hfin
    have hν : (wallWindow Q B).map Prod.snd = ν.restrict B :=
      (Measure.restrict_map measurable_snd hB).symm
    have hr := P206.record_kernel_restrict (wallCampbell Q) Prod.snd id
      measurable_snd aemeasurable_id K hK hB
    have hr' : (wallWindow Q B).map (fun x => (x.2, L x)) =
        ((wallWindow Q B).map Prod.snd).compProd (K.map L) := by
      have : SFinite (((wallCampbell Q).restrict (Prod.snd ⁻¹' B)).map Prod.snd) := by
        change SFinite ((wallWindow Q B).map Prod.snd)
        rw [hν]; infer_instance
      exact P206.record_kernel_map ((wallCampbell Q).restrict (Prod.snd ⁻¹' B)) Prod.snd id
        measurable_snd aemeasurable_id K hr hL
    have : IsFiniteMeasure ((wallWindow Q B).map Prod.snd) := by
      rw [hν]
      exact ⟨by simpa using measure_spanningSets_lt_top ν n⟩
    have heq : K' =ᵐ[(wallWindow Q B).map Prod.snd] K.map L :=
      Kernel.ae_eq_of_compProd_eq (hj.trans hr')
    rw [← hν]
    filter_upwards [heq, hg] with W hW hg
    rw [← Kernel.map_apply K hL, ← hW]
    exact hg
  have hu := (ae_restrict_iUnion_iff (μ := ν) (spanningSets ν)
    (fun W => GoodWall W ((K W).map L))).2 hloc
  rwa [iUnion_spanningSets, Measure.restrict_univ] at hu

/-- Sample properties pass to almost every conditional law; no measurability is needed. -/
theorem ae_kernel {μ : Measure PalmSample} [SFinite (μ.map Prod.snd)]
    (K : Kernel S10.Wall PalmSample) [IsMarkovKernel K]
    (hK : μ.map (fun x => (x.2, x)) = (μ.map Prod.snd).compProd K)
    {P : PalmSample → Prop} (hP : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ W ∂μ.map Prod.snd, ∀ᵐ x ∂K W, x.2 = W ∧ P x := by
  let := P204.wall_measurableEq
  have hm : Measurable (fun x : PalmSample => (x.2, x)) := measurable_snd.prodMk measurable_id
  have hq : Measure.QuasiMeasurePreserving Prod.snd (μ.map fun x => (x.2, x)) μ := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_map measurable_snd hm]
    exact (Measure.map_id (μ := μ)).le.absolutelyContinuous
  have hd : ∀ᵐ y ∂μ.map (fun x => (x.2, x)), y.2.2 = y.1 := by
    rw [ae_map_iff hm.aemeasurable (measurableSet_eq_fun measurable_snd.snd measurable_fst)]
    exact ae_of_all _ fun _ => rfl
  have ha := hd.and (hq.ae hP)
  rw [hK] at ha
  exact Measure.ae_ae_of_ae_compProd ha

end CriticalFK.P1170
