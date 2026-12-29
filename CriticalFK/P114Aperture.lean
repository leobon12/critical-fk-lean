import CriticalFK.P114Fields
import CriticalFK.P114Marks
import CriticalFK.P114Common
import CriticalFK.P112Pinch

/-! P114: L4.8b, all clauses but the last one, almost surely. The hypothesis `NegativeAperture`
of `L4_8b_cut` is proved in `P114Negative2.lean` (`negative_of`), which gives `L4_8b_of`. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P114
open CriticalFK.S05

/-- **L4.8b from its negative clause**, which is `negative_of` in `P114Negative2.lean`. -/
theorem L4_8b_cut (h1 : CriticalFK.S05.U4_4_exploration) (h2 : CriticalFK.S05.U4_5_seam)
    (h3 : CriticalFK.S05.L4_7) (h4 : CriticalFK.S05.U4_4_stable) (h5 : CriticalFK.S05.U4_4_clock)
    (h6 : CriticalFK.S05.ExplorationRegularity) (h7 : CriticalFK.S05.ExplorationReadout)
    (hneg : AEStack NegativeAperture) : CriticalFK.S05.L4_8b := by
  intro γ hγ
  have hms : MeasurableSet positiveSplits :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  filter_upwards [(P103.U4_5_closure_of h1).2 γ hγ, h2 γ hγ, cut_regular h3 hγ, no_common h4 hγ, jump_states h6 h5 hγ,
    hneg γ hγ, h6 γ hγ, h7 γ hγ, ae_restrict_mem hms] with z hcl hseam hcut hone hjs hng h6z h7z hz
  intro S hS
  obtain ⟨hX, hP, hreg⟩ := h6z
  obtain ⟨S', hadm, hS'⟩ := hjs
  have hdead : ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ t, ¬ Survives (pinchRun γ p.1 p.2) t →
      (pinchRun γ p.1 p.2).lengths.val t = 0 := by
    filter_upwards [hreg] with p hp t ht
    exact (hp.2.2.2.2.2.2.1 t ht).2
  have hcut' : ∀ᵐ p ∂(J γ z).prod (branchLaw (kappa γ)), ∀ n, JumpStop (pinchExplorationLaw γ z) (S' n) →
      ∀ i : Bool, let e := pinchRun γ p.1 p.2
        e.lengths.val (S' n e) ∈ positiveSplits → sideValue (jump e.lengths (S' n e)) i ≠ 0 →
        (∃ b, e.remaining (S' n e) = some b ∧ Reg b.disk.1.2.2) ∧
        ∃ c, cutAt e (S' n e) i = some c ∧ Reg c.disk.1.2.2 := by
    refine ae_all_iff.2 fun n => ?_
    by_cases hn : JumpStop (pinchExplorationLaw γ z) (S' n)
    · filter_upwards [ae_all_iff.2 fun i => hcut (S' n) hX hP hdead hn i] with p hp _ i
      exact hp i
    · exact ae_of_all _ fun p h => absurd h hn
  filter_upwards [hcl S' hadm, hseam, hreg, h7z, P112.PinchAccessSpecification_of h1 γ hγ z hz,
    ae_of_ae_map hX hone, hS', hcut', hng S hS] with p a1 a2 a3 a4 a5 a6 a7 a8 a9
  obtain ⟨-, -, -, -, hpos, -, -, hon, hoff⟩ := a3
  refine aperture_of_negative (S' := fun n => S' n (pinchRun γ p.1 p.2)) hγ.2.2.ne a1 a2.1 hpos hon
    (fun n c hc => ⟨(hoff n c hc).1, (hoff n c hc).2.1⟩)
    (fun n c hc => ⟨(a4.2 n c hc).1, (a4.2 n c hc).2.2.1⟩)
    (fun n c hc => (a5 n c hc).2.2) a6 (fun k c hc hs hl => ?_) a9
  obtain ⟨n, hn, e⟩ := a7 k c hc hs hl
  refine ⟨⟨n, e⟩, fun i h8 h9 => ?_⟩
  have := a8 n hn i
  simp only [e] at this
  exact this h8 h9

end CriticalFK.P114
