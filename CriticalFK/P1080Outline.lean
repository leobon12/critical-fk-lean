import CriticalFK.P1080Basic

/-! Initial reduction to the quantitative comparison on the specified
product. This is an outline only, not an assertion of its premise. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1080
open S10 P801

def QuantitativePairStar (h : PlaneField) (S T : WallSystem) : Prop :=
  ∀ W V s t, Occurs S W → Occurs T V → W.side s ⊆ V.side t →
    2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| →
    ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t

theorem pairStar_of_quantitative {p : Bool} {h : PlaneField} {S T : WallSystem}
    (hvS : ValidSystem p S) (hvT : ValidSystem p T)
    (hgS : SphericalHierarchy h S) (hgT : SphericalHierarchy h T)
    (hs : QuantitativePairStar h S T) : P1014.PairStar h S T := by
  intro W V s t hW hV hsub hne
  exact hs W V s t hW hV hsub (side_mean_gap hvS hvT hgS hgT hW hV s t hne)

def ProductStar : Prop :=
  S43.U6_1a → S43.WholePlane → JointLocality → BoundaryComparison →
  X6.Coalesce → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
        QuantitativePairStar x.1.rep x.2.1 x.2.2 ∧
        QuantitativePairStar x.1.rep x.2.2 x.2.1

theorem Gap1_outline (hC : S02.CLE4SphereLaw) (hs : ProductStar) :
    P1014.Gap1 := by
  intro hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  letI := hK
  letI := hL
  have hn := product_nonempty K L heK heL
    (preliminary_nonempty hC hQ) (preliminary_nonempty hC hR)
  have hst := hs hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  have hg := P1014.product_rep_hierarchies hQ hR hgQ hgR K L heK heL
  have hvQ : ∀ᵐ x ∂auxiliaryLaw.compProd K, ValidSystem p x.2 := by
    rw [heK]
    exact hQ.2.2.1.mono fun _ h => h.1
  have hvR : ∀ᵐ x ∂auxiliaryLaw.compProd L, ValidSystem p x.2 := by
    rw [heL]
    exact hR.2.2.1.mono fun _ h => h.1
  filter_upwards [hn, hst, hg,
    P206.ae_conditional_product_left (η := L) hvQ,
    P206.ae_conditional_product_right (κ := K) hvR] with x hn hs hg hvS hvT
  exact ⟨hn.1, hn.2,
    pairStar_of_quantitative hvS hvT hg.1 hg.2 hs.1,
    pairStar_of_quantitative hvT hvS hg.2 hg.1 hs.2⟩

end CriticalFK.P1080
