import CriticalFK.P977Post
import CriticalFK.P463Readout

/-! `P928.Gap3`. The readers of `P977Child` and `P977Post` need no exterior
equation: they concern charts cut to the closed disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P977
open S05 S07 P474 P928

/-- `P928.Gap3` with the selected chart cut to the closed unit disk. -/
def Gap3_repaired : Prop := UniversalBranchReader →
  ∀ (X : Type) [MeasurableSpace X] (μ : Measure X), IsFiniteMeasure μ →
  ∀ (s : X → LaunchState), (∀ x, Shaped (s x)) → Readable μ s →
    (∀ k : X → ℕ, AEMeasurable k μ →
      JointVersion μ (fun x => ((s x).branch.exploration.offspring (k x)).elim id
        (fun ch => (s x).intoAncestor ∘ cl ch.chart))) ∧
    (∀ t : X → ℝ≥0, AEMeasurable t μ →
      JointVersion μ (fun x => ((s x).branch.exploration.remaining (t x)).elim id
        (fun c => (s x).intoAncestor ∘ cl c.chart)))

/-- True with the present definitions. -/
theorem Gap3_repaired_of (ht : S44.Q13_transport) : Gap3_repaired :=
  fun hr _ _ _ hμ _ hS hs =>
    letI := hμ
    ⟨fun _ hk => child_closed hr hS hs hk, fun _ hT => post_closed ht hr hS hs hT⟩

theorem cl_component (outside : P463.Outside) (U : Set ℂ) :
    cl (componentChart U) = componentChart U := by
  funext z
  by_cases hz : ‖z‖ ≤ 1
  · exact ite_eq_left hz
  · rw [cl, ite_eq_right hz, outside U z (lt_of_not_ge hz)]

/-- The exact target, from the exterior values of the corrected chart definition. -/
theorem Gap3_after (outside : P463.Outside) (ht : S44.Q13_transport) : P928.Gap3 := by
  intro hr X _ μ hμ b s hS hs
  obtain ⟨hc, hp⟩ := Gap3_repaired_of ht hr X μ hμ s hS hs
  constructor
  · intro k u hk
    refine (hc k hk).congr (ae_of_all _ fun x => ?_)
    dsimp only [childStep]
    cases hn : (s x).branch.exploration.offspring (k x) with
    | none => rfl
    | some ch =>
      obtain ⟨U, he, -⟩ := child_chart (hS x) hn
      simp only [Option.elim_some, S44.childLaunch, he, cl_component outside]
  · intro t u hT
    refine (hp t hT).congr (ae_of_all _ fun x => ?_)
    dsimp only [postStep]
    rw [remaining_eq (hS x)]
    split_ifs
    · simp only [Option.elim_some, S44.postLaunch, stateAt, cl_component outside]
    · rfl

end CriticalFK.P977
