import CriticalFK.P1066Rooted
import CriticalFK.P1018Plan

/-! `P1018.Gap4` follows samplewise from the conclusions of `P1018.Gap1`,
`Gap2` and `Gap3` on the SAME conditional product. Hence it is not an
independent probabilistic step, and `P801.Gap16` needs only those three. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1066
open S10 P801 P1018

/-- The three certificates of one pair law give common cells on that law. -/
theorem smallCells_of_certificates {Q : ProbabilityMeasure WallSample} {g : Generator}
    (hm : Marginals Q g) (hr : RootedLifts Q g) (hc : Comparisons Q g) :
    ∀ᵐ x ∂pairLaw Q g, SmallCommonCells univ x.2.1 x.2.2 := by
  filter_upwards [hm.2.2.2, hr, hc] with x hv hr hc
  obtain ⟨h, k, hh, hk, ea, eb, hs, ht⟩ := hr
  obtain ⟨j, hj⟩ := chart_aligned_of_lifts hh hk
  obtain ⟨h1, h2⟩ := hc h k j hh hk hj hs ht
  exact smallCommonCells_of_rooted hv.1 hv.2 ea eb hs ht h1 h2

theorem Gap4_of_gaps (h1 : P1018.Gap1) (h2 : P1018.Gap2) (h3 : P1018.Gap3) :
    P1018.Gap4 := by
  intro hF hj hb _ hx hd Q hg hl g
  exact smallCells_of_certificates (h1 Q hg g) (h2 hF hj hb hd Q hg hl g)
    (h3 hF hj hb hx hd Q hg hl g)

/-- The parent target without a separate small-cell premise. -/
theorem Gap16_of_gaps (h1 : P1018.Gap1) (h2 : P1018.Gap2) (h3 : P1018.Gap3) (h5 : P1018.Gap5) :
    P801.Gap16 :=
  P1018.Gap16_plan h1 h2 h3 (Gap4_of_gaps h1 h2 h3) h5

/-- By-product: the deterministic extraction needed for `P801.Gap12`. -/
theorem P1014_Gap3_of : P1014.Gap3 :=
  P1082.Gap3_plan dense_treeBranches treeChildren

#print axioms smallCommonCells_of_rooted
#print axioms Gap4_of_gaps
#print axioms Gap16_of_gaps
#print axioms P1014_Gap3_of

end CriticalFK.P1066
