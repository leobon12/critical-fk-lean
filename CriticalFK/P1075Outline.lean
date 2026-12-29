import CriticalFK.P1075Defs
import CriticalFK.P1013Plan

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1075
open S10 P1013

/-- Assembly separates the analytic disintegration from pole avoidance. -/
theorem Gap1_outline
    (hside : ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
      ∀ L : PalmSample → PlaneField, Measurable L →
        (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) → SideKernels Q L)
    (hpole : S43.U6_1a → U6_1c_disk →
      ∀ (p : Bool) (Q : Measure WallSample), PreliminaryCoupling p Q →
        ∀ L : PalmSample → PlaneField, Measurable L →
          (∀ᵐ x ∂wallCampbell Q, L x = liftAtWall x.1.1 x.2) →
          SideKernels Q L → ∀ᵐ x ∂wallCampbell Q, pole ∉ x.2.loop.trace) :
    P1013.Gap1 := by
  intro hF hD p Q hQ L hm he
  have hs := hside p Q hQ L hm he
  have hp := hpole hF hD p Q hQ L hm he hs
  intro B hB hfin
  obtain ⟨K, hK, hj, hk⟩ := hs B hB hfin
  refine ⟨K, hK, hj, ?_⟩
  have hp' : ∀ᵐ W ∂(wallWindow Q B).map Prod.snd, pole ∉ W.loop.trace :=
    (ae_map_iff measurable_snd.aemeasurable (P209.measurableSet_trace pole).compl).2
      (ae_restrict_of_ae hp)
  filter_upwards [hk, hp'] with W hw hpW
  exact ⟨hw.1, hpW, hw.2⟩

end CriticalFK.P1075
