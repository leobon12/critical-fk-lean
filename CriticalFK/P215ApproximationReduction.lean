import CriticalFK.P215Stability
import CriticalFK.P215Compact

/-! Separating the geometric approximation construction from protection,
open-neighborhood control, and the winding conclusion. -/
noncomputable section
open Set Filter Topology IGBlueprint
namespace CriticalFK.P215
open S10

theorem gasket_avoids_pole {G : WallGraph}
    (hb : Bornology.IsBounded (points (sideWindow G.base G.side))) :
    pole ∉ G.gasket := by
  intro hp
  obtain ⟨z, _, hz⟩ := side_closure_subset_chart hb hp.1
  exact OnePoint.coe_ne_infty z hz

/-- Endpoint-preserving density in Fréchet distance suffices for all the
quantifiers of `OrderedApproximation`, provided the gasket avoids the chart
pole. This is a deterministic reduction, not an extra skeleton hypothesis. -/
theorem orderedApproximation_of_fd {G : WallGraph}
    (hp : pole ∉ G.gasket)
    (happrox : ∀ a : Curve, a.trace ⊆ G.gasket →
      (∃ j, a.start ∈ graphBall G j ∧ a.finish ∈ graphBall G j) →
      ∀ ε > 0, ∃ j : ℕ, ∃ b : Curve, FiniteWallArcs G j b ∧
        b.start = a.start ∧ b.finish = a.finish ∧ a.fd b < ε) :
    OrderedApproximation G := by
  intro a ha hend ε hε N hN haN Z hZ hd
  have hO : IsOpen (N \ pt '' Z) :=
    hN.sdiff (hZ.image OnePoint.continuous_coe).isClosed
  have haO : a.trace ⊆ N \ pt '' Z := fun x hx =>
    ⟨haN hx, fun hz => Set.disjoint_left.mp hd hz hx⟩
  obtain ⟨d, hd0, hdN⟩ := trace_subset_of_fd hO haO
  have hw : ∃ e > 0, ∀ b : Curve, a.fd b < e → b.start = a.start →
      b.finish = a.finish → a.start = a.finish →
        ∀ z ∈ Z, ∀ k : ℤ, a.winds z k ↔ b.winds z k := by
    by_cases hac : a.start = a.finish
    · obtain ⟨e, he, hew⟩ := winding_compact_stability hac
        (fun hx => hp (ha hx)) hZ hd
      exact ⟨e, he, fun b hb hbs hbf _ => hew b hb (by rw [hbs, hbf, hac])⟩
    · exact ⟨1, one_pos, fun _ _ _ _ h => (hac h).elim⟩
  obtain ⟨e, he0, hew⟩ := hw
  obtain ⟨j, b, hb, hbs, hbf, hdist⟩ := happrox a ha hend
    (min ε (min d e)) (lt_min hε (lt_min hd0 he0))
  have hbO := hdN b (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨j, b, hb, hbs, hbf, hdist.trans_le (min_le_left _ _),
    fun x hx => (hbO hx).1, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun x hx hx' => (hbO hx').2 hx
  · exact hew b (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hbs hbf

end CriticalFK.P215
