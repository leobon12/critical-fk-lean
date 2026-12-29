import CriticalFK.P1081Counting

/-! Initial outline: one direction on counted pairs suffices. Reversing
the kernels uses the exact product law and no alternative coupling. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1081
open S10 P801

def CountedExclusion : Prop :=
  S43.U6_1a → S43.WholePlane → JointLocality → BoundaryComparison →
  X6.Coalesce → CrosscutExclusion → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ᵐ y ∂pairCampbell (auxiliaryLaw.compProd (K.prod L)), CountedCrosscut y

theorem Gap2_outline (hc : CountedExclusion) : P1014.Gap2 := by
  intro hF hW hj hb hw hx hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  let := hK
  let := hL
  have ha := pairCrosscut_of_counted
    (hc hF hW hj hb hw hx hd p Q R hQ hR hgQ hgR K L hK hL heK heL)
  have hb' := ae_product_swap (K := K) (L := L) (pairCrosscut_of_counted
    (hc hF hW hj hb hw hx hd p R Q hR hQ hgR hgQ L K hL hK heL heK))
  exact ha.and hb'

end CriticalFK.P1081
