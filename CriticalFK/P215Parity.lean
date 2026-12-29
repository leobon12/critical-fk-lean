import CriticalFK.P215Graph
import CriticalFK.S10StatementsWalls

noncomputable section
open Set MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P215
open S10

theorem kind_eq_false_iff (G : WallGraph) (L : ST3.Loop) :
    G.kind L = false ↔
      L = G.base.loop ∨ ∃ W, DirectChild G.ordinary G.base G.side W ∧ L = W.loop := by
  simp only [WallGraph.kind, decide_eq_false_iff_not, not_and, not_not]
  tauto

theorem ordinary_of_kind_false {G : WallGraph}
    (hbase : Occurs G.ordinary G.base) {L : ST3.Loop} (hk : G.kind L = false) :
    ∃ W, Occurs G.ordinary W ∧ L = W.loop := by
  rcases (kind_eq_false_iff G L).mp hk with rfl | ⟨W, hW, rfl⟩
  · exact ⟨G.base, hbase, rfl⟩
  · exact ⟨W, hW.1, rfl⟩

theorem shifted_of_kind_true {G : WallGraph} {L : ST3.Loop}
    (hv : G.vertex L) (hk : G.kind L = true) :
    ∃ W, Occurs G.shifted W ∧ L = W.loop := by
  have hn : ¬ (L = G.base.loop ∨
      ∃ W, DirectChild G.ordinary G.base G.side W ∧ L = W.loop) := by
    intro h
    have := (kind_eq_false_iff G L).mpr h
    simp [hk] at this
  rcases hv with h | h | ⟨W, hW, he, _⟩
  · exact (hn (Or.inl h)).elim
  · exact (hn (Or.inr h)).elim
  · exact ⟨W, hW, he⟩

theorem adjacent_kind_ne {G : WallGraph}
    (hbase : Occurs G.ordinary G.base)
    (ho : ∀ W V, Occurs G.ordinary W → Occurs G.ordinary V → W.loop ≠ V.loop →
      Disjoint W.loop.trace V.loop.trace)
    (he : ∀ W V, Occurs G.shifted W → Occurs G.shifted V → W.loop ≠ V.loop →
      Disjoint W.loop.trace V.loop.trace)
    {L M : ST3.Loop} (ha : G.adjacent L M) : G.kind L ≠ G.kind M := by
  intro hk
  cases hL : G.kind L with
  | false =>
      obtain ⟨W, hW, rfl⟩ := ordinary_of_kind_false hbase hL
      obtain ⟨V, hV, rfl⟩ := ordinary_of_kind_false hbase (hk ▸ hL)
      exact Set.disjoint_iff_inter_eq_empty.mp (ho W V hW hV ha.2.2.1) ▸
        ha.2.2.2 |>.ne_empty rfl
  | true =>
      obtain ⟨W, hW, rfl⟩ := shifted_of_kind_true ha.1 hL
      obtain ⟨V, hV, rfl⟩ := shifted_of_kind_true ha.2.1 (hk ▸ hL)
      exact Set.disjoint_iff_inter_eq_empty.mp (he W V hW hV ha.2.2.1) ▸
        ha.2.2.2 |>.ne_empty rfl

/-- Only the same-parity disjointness clause of P6.1 geometry is needed. -/
theorem L6_9_bipartite_of (h : CriticalFK.S10.P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      ∀ L M, (graphAt J W s).adjacent L M →
        (graphAt J W s).kind L ≠ (graphAt J W s).kind M := by
  filter_upwards [h.2.2.2.1] with J hJ
  intro W hW s L M ha
  exact adjacent_kind_ne hW (hJ.2.2 false).2.2.2 (hJ.2.2 true).2.2.2 ha

end CriticalFK.P215
