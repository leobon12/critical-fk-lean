import CriticalFK.P1877Works
import CriticalFK.P1877Access
import CriticalFK.P1877Pairings

/-! P1877: the plan of the metric effect of the recipes (`H20.Gap8`, pp.163--167). Proved here: the two ways (`Access_of`), the pairings
(`Pairings_of`), the almost sure facts about the metric (`P1877Fields`), the selection of the arrivals (`P1877Select`), the competitor and
the crossing (`P1877Cross`), the kit of one chamber (`P1877Kit`), the finite family with the measurable choice (`P1877Family`,
`P1877Works`). Four pieces are left; three of them are deterministic. Interfaces: `P1877Defs`, `P1877Claims`; tools: `P1877Tools`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1877
open I01

/-- The functions of one recipe (`Scenes`, planar geometry and cutoffs only). t j = end of the way j, δ₀ and μ from compactness: the ball
of radius 2 δ₀ around t j is in the tip ball off closure V, the 2 μ-neighbourhood of the closed balls of radius Q is in Bd. Then ε₁ < ε/2
and ρ' small against everything, h = 4 ρ', δ = ρ'/4. Core j = {‖w‖ = 2 - 2ε₁, dist w (x j) ≤ 5d/2} ∪ (way j after its last time at radius
2 - 2ε₁) ∪ closedBall (t j) δ₀: compact, connected, the two are disjoint. U j = thickening ρ' (Core j), M j = cthickening 3ρ' (Core j),
C = closure V ∪ closed tip balls of radius Q. O = {‖w‖ < 1+κ} ∪ {‖w‖ > 2 - 2ε₁}; S = ({dist to C < ρ'} minus {dist to the cores ≤ 2ρ'})
∪ balls (at' i) ρ for i ∈ I; candidates = a ρ'-net of the part of Core j within 3ρ' of its tip ball. K = complement of O ∪ S.
g = b φ_C + (max T 0 + |b|) φ_Z with φ_C = 1 near closure S and support off closure O, φ_Z = 1 on cthickening δ K and support in the
thickening 2δ; ϱ = 2 - 2ε₁ + 2δ. Tools: `P376.exists_plateau_neighborhood`, `IsOpen.exists_contDiff_support_eq` (for χ),
`IsCompact.exists_thickening_subset_open`, `Metric.finite_approx_of_totallyBounded`, `IsConnected.thickening`-type lemmas. ρ must be
smaller than the distance of the candidates of one side to the other tube; this bound does not depend on ρ'. -/
def Gap1 : Prop := Scenes

/-- One event of the fields with moduli of the metric (`Cutoffs`). `Fits` only sees the internal metric of the window: the ball of radius
`rad n` ≤ 1/8 around a point of `zone` is inside `shellWindow`, and a path which leaves it pays the lower modulus there. In the window the
metric of the shell c is weight(label) times the local metric of the read field `zoom c F`: `P1746.shell_metric`, `P1746.crossing`; under
the law of the fields itself use `fieldLaw_ac`, `local_ae`, `length_ae` (`P1877Fields`) with the clauses `similarity` and `homogeneous` of
`P02.L2_10_of`. For the prototype (10,1,0) the moduli exist almost surely: the metric has the Euclidean topology
(`IsLocalLengthMetric.topology`, `P521.uniform_topology`, `uniform_small`, `internal_ball_eq`), so inf and sup over the compact zone are
positive. Reg = ⋂ n of the events with constants lo n, hi n of probability ≥ 1 - η 2^(-n-1) (`P1464.Small`, `exists_tested`, `exists_event`:
the conditions on a countable dense set of points are measurable in the local metric, and pass to all points by continuity). The law of the
fields may be 0 or a probability measure (`law_cases`). -/
def Gap2 : Prop :=
  ∀ (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryExtractions Ω), Cutoffs x.val ξ D

/-- The joins of one recipe (`Cheap`, deterministic). (1) For J large the closed tube N j has diameter ≤ e λ w / 2 in the new metric: a
finite net of centres in {χ > 0} within hi n of all points of N j (old join `Fits.join`, weight ≤ e^(ξ sup g)), and a compact connected set
in U j through the centres (`IsOpen.isConnected_iff_isPathConnected`), on a neighbourhood of which χ ≥ η: cost C e^(ξ(sup g - J η)) w by
`chain_cost`, with one C for all shells. (2) From p j to t j an old path of cost < (e β + tiny) w in the ball of radius Q (`Tips`); let y be
its first point in M j (`deep`, `room_M`). Before y the recipe is ≤ b (`free`), so the new cost is at most e λ w. `rim` gives a candidate i
within h of y; y is not in the ball of radius δ₀ around t j, so the path still has to pay lo n₀ w after y, hence i is close to p j and
open; `gate_free` makes the join from y to the gate cheap; `gate_tube` puts the gate into N j. Sum ≤ 7/4 e λ w. (3) `cap_in`: from the circle
to the radius ϱ along an old join, up to its first point at radius ϱ, where g = 0. Tools: `internal_le_weight` (`P1877Cross`), `first_in`,
`piece_*` (`P1877Select`), `P376.U9_4d_positive_centers_of`. -/
def Gap3 : Prop := Cheap

/-- The passage (`Passage`, deterministic). The recipe vanishes outside the circle of radius 2. A new shortest path meets the circle, else
the old distance would be too small; between its first and last point there it has length ≤ Λ w. In this part an excursion outside the
tubes which contains a point w off O ∪ S cannot leave the ball of radius δ around w (`wall`, cost e^(ξT) lo n w > Λ w); so an excursion from
one tube to the other (`far`) and an excursion from or to the circle (`cap_in`: g = 0 there, T > 0) stays in O ∪ S, hence in O or in S. If no
excursion joins the two tubes, or if one does in O, then `cap_out` puts its ends (or the first and last point of the only tube) within 3d
of x i, x j; there g ≥ 0, so the old cost is ≤ Λ w, and with joins over distances ≤ 10d (`Fits.join`) and the near-optimal hits the old
distance would be < both entries + 2 lo 0 w. So some excursion joins the tubes in S. Adjacent visits: the times in N 0 and in N 1 are
disjoint compact sets. Tools: `arc_length`, `weighted_length_ge`, `internal_le`, `join_in`, `P377.E9_7_geometric_of`. Estimate 350 to 450
lines. -/
def Gap4 : Prop := Passage

/-- **`H20.Gap8` from the four pieces.** -/
theorem Gap8_plan (h1 : CriticalFK.P1877.Gap1) (h2 : CriticalFK.P1877.Gap2) (h3 : CriticalFK.P1877.Gap3) (h4 : CriticalFK.P1877.Gap4) :
    CriticalFK.H20.Gap8 :=
  assembly Access_of h1 h2 (fun _ _ _ x => Pairings_of x.property.1) h3 h4

end CriticalFK.P1877

#print axioms CriticalFK.P1877.Gap8_plan
