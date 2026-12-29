import CriticalFK.P1017Marginals
import CriticalFK.P801Plan

/-! Independent stochastic obligations after marginal geometry, local lift
alignment, descendant agreement, and opposite-parity normalization. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
namespace CriticalFK.P1017
open S10 P801

/-- On finite whole-loop Palm windows apply Bayes to the exact exterior
kernel; full-field removal retains the marked physical loop. Exhaust the
windows and transfer through determination to the selected walls, in both
orders. Use P203Kernels, P208Sampling, P204OffWall and
P1017.exteriorPair_marginals (P1017Marginals.lean). No arc conditioning or L6_2. -/
def Gap1 : Prop :=
  S43.U6_1a → S10.U6_1b → S10.U6_1h → S10.U6_1c_removal →
  JointLocality → BoundaryComparison → CrosscutExclusion → UniversalGibbs →
  ∀ (U : Window) (p : Bool), ∀ᵐ x ∂exteriorPairLaw U,
    SameContainedWalls (onSphere U) (walls p x.2.1) (walls p x.2.2)

/-- Realize the two selected parity systems in one field and apply
JointLocality, BoundaryComparison and CrosscutExclusion on finite
whole-loop Palm windows, then exhaust the counted pairs. Prove STAR,
proper-component exclusion and equal-side height rigidity in both orders.
Use P208Sampling, P204OffWall and P1017.selected_hierarchy_rep
(P1017Marginals.lean); actualLevel_change_lift (P1017Geometry.lean)
puts both means in J.rep. -/
def Gap2 : Prop :=
  S43.U6_1a → S10.U6_1b → S10.U6_1h → S10.U6_1c_removal →
  JointLocality → BoundaryComparison → CrosscutExclusion → UniversalGibbs →
  ∀ᵐ J ∂auxiliaryLaw,
    CellComparison univ J.rep J.rep (walls false J) (walls true J) 0 ∧
    CellComparison univ J.rep J.rep (walls true J) (walls false J) 0

/-- All remaining deterministic and marginal clauses are discharged here. -/
theorem pairRealization_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hg : UniversalGibbs)
    (hc : ∀ (U : Window) (p : Bool), ∀ᵐ x ∂exteriorPairLaw U,
      SameContainedWalls (onSphere U) (walls p x.2.1) (walls p x.2.2))
    (hp : ∀ᵐ J ∂auxiliaryLaw,
      CellComparison univ J.rep J.rep (walls false J) (walls true J) 0 ∧
      CellComparison univ J.rep J.rep (walls true J) (walls false J) 0) :
    PairRealization := by
  constructor
  · intro U p
    filter_upwards [exteriorPair_geometry hb hh hg U p, hc U p] with x hx hs
    have hd := descendants_of_contained hs
    exact ⟨x.2.1.rep, x.2.2.rep, hx.1, hx.2.1, hx.2.2, hd.1, hd.2, hs⟩
  · filter_upwards [selected_hierarchy_rep hb hh hg false,
      selected_hierarchy_rep hb hh hg true, hp,
      selected_normalization hb hh] with J hfalse htrue hcomp hn
    exact ⟨J.rep, Lib.N21_2.reduce_rep commonPeriod_pos J,
      hfalse, htrue, hcomp.1, hcomp.2, hn false true, hn true false⟩

/-- The exact original Gap15, with two independent remaining obligations. -/
theorem Gap15_plan (h1 : Gap1) (h2 : Gap2) : P801.Gap15 := by
  intro hF hb hh hR hj hc hn hg
  exact pairRealization_of hb hh hg (h1 hF hb hh hR hj hc hn hg)
    (h2 hF hb hh hR hj hc hn hg)

end CriticalFK.P1017
