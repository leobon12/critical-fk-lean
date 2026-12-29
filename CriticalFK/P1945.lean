import CriticalFK.P1945Touch
import CriticalFK.P1945Node
import CriticalFK.P1854Plan

/-! P1945: **`P1854.Gap6`**: charts, numbers and lengths are random variables, and the charts are those of critical disks with a free field. The laws along
one tape are those of P1940 (`P1940.Known`), so the hypothesis `ChainAt` of the plan is not used. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1945
open P1854

/-- **`P1854.Gap6`.** -/
theorem Gap6_of (h1 : CriticalFK.S44.P5_3) (h3 : CriticalFK.S44.Q13_fresh) (h4 : CriticalFK.S44.Q17_return)
    (h5 : CriticalFK.S44.Q17_clock) (h6 : CriticalFK.S44.R_jumpNodes) (h7 : CriticalFK.S02.CLE4SphereLaw) (h8 : CriticalFK.S10.P6_1) :
    CriticalFK.P1854.Gap6 := by
  intro _ Λ hΛ hN hA
  have ht := P460.Q13_trunk_of
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have h2 : S44.TourUnique := P462.TourUnique_of ht hl (P461.Q13_slow_of ht hl (P460.Q13_meet_of P201.U6_1a_new))
  have K := P1940.known_of h1 h2 h3 h4 h5
  obtain ⟨M, D, m, R⟩ := callers_meas h7 h8 hΛ
  have H : Setting Λ M D m := ⟨hΛ, K, R, good_ae h7 h8 hΛ K hA⟩
  exact ⟨picks_meas H, birth_law H hN, root_meas H, numbers_meas H, touch_meas H, nodes_law H h6 hN⟩

end CriticalFK.P1945
#print axioms CriticalFK.P1945.Gap6_of
