import CriticalFK.P2063Kids
import CriticalFK.P2011Plan
import CriticalFK.P1700Fan

/-! P2063: `P2011.Gap2` from the limit clauses for the root caller and its children in the placements of the coupling. -/
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2063
open I01 P579 P1491 P2011 S48

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {q : ℝ × (Bool → Z)}

/-- The coupling in a scene. -/
def ofScene (S : Scene Φ q) : Coupled Φ q := ⟨S.P, S.x, S.E, S.H, S.pos, S.scale, S.run⟩

/-- All limit clauses for one side. -/
structure Clauses (S : Coupled Φ q) (red : Bool) : Prop where
  rim : S.Rim red
  far : S.Far red
  step : ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' → ∃ σ, S.StepAt red i c' σ ∧ S.Balanced red σ
  kidRim : ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' → S.KidRim red i c'
  kidFar : ∀ i c', (stepOf Φ q red).piece (bySize (stepOf Φ q red).path i) = some c' → S.KidFar red i (bySize (stepOf Φ q red).path i)

/-- The regularity of almost every pair of fans, and all jumps are listed. -/
theorem nice_ae [StandardBorelSpace Ω] [StandardBorelSpace Z] (h : IsFan Φ) : ∀ᵐ q ∂pairFanLaw Φ, Nice Φ q ∧ ∀ side, P660.Onto Φ (q.2 side) := by
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, P484.Her T 2 (Φ.node z a) := ae_all_iff.2 fun a =>
    ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le (P484.ae_her h.1 2))
  filter_upwards [fan_ae h (P660.fan_good h), fan_ae h h1, fan_ae h (P660.onto_ae h)] with q a1 a2 a3
  exact ⟨⟨fun side a => (a1 side a).1, fun side n => ((a2 side []).2 n).1.1⟩, a3⟩

theorem early_of (S : Scene Φ q) (hN : Nice Φ q) (hO : ∀ side, P660.Onto Φ (q.2 side)) (hC : Clauses (ofScene S) S.red) : ∃ σ, S.EarlyAt σ := by
  choose c hc hs using fun j => scene_same (S.seen j) (S.joined j) (S.chart j)
  let D : Drawn (ofScene S) S.red S.m := ⟨_, _, S.G, S.target, S.h, S.κ, S.small, S.settles, c, hc, hs⟩
  have key : ∀ n, ∃ σ : ℕ → ℕ, ∀ c', (stepOf Φ q S.red).piece n = some c' → ∃ i, Drawn.Fixed (ofScene S) S.red n c' i σ := by
    intro n
    cases hp : (stepOf Φ q S.red).piece n with
    | none => exact ⟨0, fun c' h => by cases h⟩
    | some c' =>
      obtain ⟨i, rfl⟩ := hO S.red [] n ((P484.piece_iff (hN.step S.red []) n).1 (Option.isSome_iff_exists.2 ⟨c', hp⟩))
      obtain ⟨σ, h1, h2⟩ := hC.step i c' hp
      refine ⟨σ, fun c'' h => ?_⟩
      obtain rfl := Option.some.inj h
      exact ⟨i, hp, rfl, h1, h2, hC.kidRim i c' hp, hC.kidFar i c' hp⟩
  choose σ hσ using key
  exact ⟨σ, D.early S.a_pos S.clock S.ratio hN hC.rim hC.far hσ⟩

/-- **The target from the limit clauses.** -/
theorem gap2_of_clauses (h : Almost fun S red => Clauses S red) : P2011.Gap2 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [nice_ae hΦ, h Ω Z T Φ hΦ h0] with q h1 h2 S
  exact early_of S h1.1 h1.2 (h2 _ _)
end CriticalFK.P2063
#print axioms CriticalFK.P2063.gap2_of_clauses
