import CriticalFK.P2024Plan
import CriticalFK.P2082
import CriticalFK.P1863Start
import CriticalFK.P229Match

/-! P2194, part 1: what is used of one branch (`Sure`), and that all branches of almost every exploration have it. No scaling is needed: `P1863.exists_version` carries every property of
almost every mixed cut to the branches. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2194
open I01 P2024
open S07 (completedTrunk cutReadout CutSample)

/-- One branch. -/
structure Sure (B : S07.CriticalBranch) : Prop where
  ball : ∀ t, completedTrunk B t ∈ Metric.closedBall (0 : ℂ) 1
  kid : ∀ i c, B.exploration.offspring i = some c → c.chart '' Metric.ball 0 1 ⊆ Metric.closedBall 0 1
  matched : S07.MatchedJumps B
  contacts : Contacts B
  near : Neighbour B

theorem sure_of {c : CutSample} (h : P1863.Fair c) (hm : S07.MatchedJumps (cutReadout 2 c)) (hc : Contacts (cutReadout 2 c)) (hn : Neighbour (cutReadout 2 c)) : Sure (cutReadout 2 c) := by
  refine ⟨fun t => ?_, fun i d hd => (h.cut.point i d hd).2.1.trans Metric.ball_subset_closedBall, hm, hc, hn⟩
  unfold S07.completedTrunk
  split_ifs
  · exact mem_closedBall_zero_iff.2 (P100.trace_le h.gen.fair h.marks _)
  · exact P1863.circle_closed h.marks.2.1

theorem sure_ae (H : P1860.CutInputs) (g1 : P2024.Gap1) (g2 : P2024.Gap2) {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] {q : Kernel K13.Input K13.Data} (hq : K13.IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n j, K13.Met r.2.1 n → Sure (K13.branchOf r.2.1 n j) := ae_all_iff.2 fun n => ae_all_iff.2 fun j => by
  obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n j (p := fun c => Sure (cutReadout 2 c)) fun ρ hf hρ => by
    have h1 := P1863.ae_fair H.h53' (P460.Q13_loops_of P201.U6_1a_new) (P460.Q13_meet_of P201.U6_1a_new) H.dense H.clock ρ hf hρ
    have h2 := P475.ae_mixed hρ fun σ hσ => (H.mixed σ hσ).and ((g1 σ hσ).and (g2 σ hσ))
    filter_upwards [h1, h2] with c a b using sure_of a b.1.2.2.2.2.1 b.2.1 b.2.2
  exact hY.mono fun r h m => (h m).2

end CriticalFK.P2194
#print axioms CriticalFK.P2194.sure_ae
