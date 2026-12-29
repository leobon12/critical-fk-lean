import CriticalFK.P801Plan
import CriticalFK.P1014CommonLift
import CriticalFK.P1014Chains

/-! Remaining parts of P801.Gap12. Both comparisons use the same real
representative, so the final integer shift is zero. All probability
statements below concern the specified product of the original kernels. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1014
open S10 P801

/-- The STAR clause, without an unnecessary global-window argument. -/
def PairStar (h : PlaneField) (S T : WallSystem) : Prop :=
  ∀ W V s t, Occurs S W → Occurs T V → W.side s ⊆ V.side t →
    realSideMean h W s ≠ realSideMean h V t →
    ∃ X u, DirectChild T V t X ∧ W.side s ⊆ X.side u ∧ X.side u ⊆ V.side t

/-- The proper-component clause, including one-contact full-circle arcs. -/
def PairCrosscut (h : PlaneField) (S T : WallSystem) : Prop :=
  ∀ W V s t, Occurs S W → Occurs T V →
    2 * heightGap ≤ |realSideMean h W s - realSideMean h V t| →
    ¬ ProperBoundaryComponent (W.side s) (V.side t)

/-- Actual-product STAR. Retain whole-loop Palm windows, earlier layers,
exterior observations and success flags; establish AdmissiblePair before
using BoundaryComparison; same-parity integer spacing supplies its 2λ gap.
Use P203Kernels and P38AllRadii to exhaust the
windows, and P206Product for marginal null sets. Include nonemptiness of
both marginal systems (the shared CLE-law migration is relevant here). -/
def Gap1 : Prop :=
  S43.U6_1a → S43.WholePlane → JointLocality → BoundaryComparison →
  X6.Coalesce → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
        (∃ W, Occurs x.2.1 W) ∧ (∃ V, Occurs x.2.2 V) ∧
        PairStar x.1.rep x.2.1 x.2.2 ∧ PairStar x.1.rep x.2.2 x.2.1

/-- Actual-product proper-component exclusion. Localize each counted
pair and retain the complete records on the failure branch as well.
Apply CrosscutExclusion to these admissible records, then exhaust the
finite Palm windows in both orders. Use P203Kernels, P38BoundarySeparation,
and sphericalHierarchy_of_realLift to identify real heights. -/
def Gap2 : Prop :=
  S43.U6_1a → S43.WholePlane → JointLocality → BoundaryComparison →
  X6.Coalesce → CrosscutExclusion → DiskStabilization →
  ∀ (p : Bool) (Q R : Measure WallSample),
    PreliminaryCoupling p Q → PreliminaryCoupling p R →
    FullSphereGibbs Q → FullSphereGibbs R →
    ∀ K L : Kernel AuxiliaryField WallSystem,
      IsMarkovKernel K → IsMarkovKernel L →
      auxiliaryLaw.compProd K = Q → auxiliaryLaw.compProd L = R →
      ∀ᵐ x ∂auxiliaryLaw.compProd (K.prod L),
        PairCrosscut x.1.rep x.2.1 x.2.2 ∧ PairCrosscut x.1.rep x.2.2 x.2.1

/-- Deterministic common-cell extraction. In each side tree, dense
children and shrinkage give a basis; both child signs make arbitrarily
large height excursions dense. Baire gives a common dense set of branch
points with nonperiodic original heights. Identify immediate tree children
with DirectChild using SideTree's reverse clause, and apply chain_common
in P1014Chains to arbitrarily small sandwiches. -/
def Gap3 : Prop :=
  ∀ (p : Bool) (h : PlaneField) (S T : WallSystem),
    ValidSystem p S → ValidSystem p T →
    SphericalHierarchy h S → SphericalHierarchy h T →
    (∃ W, Occurs S W) → (∃ V, Occurs T V) →
    PairStar h S T → PairStar h T S → SmallCommonCells univ S T

theorem cellComparison_of_parts {h : PlaneField} {S T : WallSystem}
    (hS : SphericalHierarchy h S) (hT : SphericalHierarchy h T)
    (hs : PairStar h S T) (hx : PairCrosscut h S T) :
    CellComparison univ h h S T 0 := by
  constructor
  · intro W V s t hW hV _ _ hsub hne
    apply hs W V s t hW hV hsub
    intro he
    simp only [sub_zero, he, sub_self, abs_zero] at hne
    linarith [heightGap_pos]
  · intro W V s t hW hV _ _ hgap
    apply hx W V s t hW hV
    simpa only [sub_zero] using hgap
  · intro W V s t hW hV _ _ he
    simpa only [sub_zero] using equal_side_mean hS hT hW hV he

/-- Exact original target, with only the three independent open pieces
as additional hypotheses. No selector, change of kernels, or new marginal
law occurs in this assembly. -/
theorem Gap12_plan (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : P801.Gap12 := by
  intro hF hW hj hb hw hx hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  letI : IsMarkovKernel K := hK
  letI : IsMarkovKernel L := hL
  have hstar := h1 hF hW hj hb hw hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  have hcross := h2 hF hW hj hb hw hx hd p Q R hQ hR hgQ hgR K L hK hL heK heL
  have hgeom := product_rep_hierarchies hQ hR hgQ hgR K L heK heL
  have hvQ : ∀ᵐ x ∂auxiliaryLaw.compProd K, ValidSystem p x.2 := by
    rw [heK]
    exact hQ.2.2.1.mono fun _ h => h.1
  have hvR : ∀ᵐ x ∂auxiliaryLaw.compProd L, ValidSystem p x.2 := by
    rw [heL]
    exact hR.2.2.1.mono fun _ h => h.1
  filter_upwards [hstar, hcross, hgeom,
    P206.ae_conditional_product_left (η := L) hvQ,
    P206.ae_conditional_product_right (κ := K) hvR] with x hs hc hg hvS hvT
  refine ⟨x.1.rep, x.1.rep, 0, hg.1, hg.2, ?_, ?_, ?_⟩
  · simpa only [Int.cast_zero, zero_mul] using
      cellComparison_of_parts hg.1 hg.2 hs.2.2.1 hc.1
  · simpa only [Int.cast_zero, zero_mul, neg_zero] using
      cellComparison_of_parts hg.2 hg.1 hs.2.2.2 hc.2
  · exact h3 p _ _ _ hvS hvT hg.1 hg.2 hs.1 hs.2.1 hs.2.2.1 hs.2.2.2

end CriticalFK.P1014
