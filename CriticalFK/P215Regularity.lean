import CriticalFK.P215Parity

/-! The simple-loop and null-family clauses exported by P6.1. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P215
open S10

theorem vertex_occurs {G : WallGraph} (hbase : Occurs G.ordinary G.base)
    {L : ST3.Loop} (hL : G.vertex L) :
    (∃ W, Occurs G.ordinary W ∧ L = W.loop) ∨
      ∃ W, Occurs G.shifted W ∧ L = W.loop := by
  rcases hL with rfl | ⟨W, hW, rfl⟩ | ⟨W, hW, rfl, _, _⟩
  · exact Or.inl ⟨G.base, hbase, rfl⟩
  · exact Or.inl ⟨W, hW.1, rfl⟩
  · exact Or.inr ⟨W, hW, rfl⟩

theorem validSystem_large_loops {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) (L₀ : ST3.Loop) {r : ℝ} (hr : 0 < r) :
    {L : ST3.Loop | (∃ W, Occurs S W ∧ L = W.loop) ∧ r ≤ L.diameter}.Finite := by
  let F := {n | ∃ W, S n = some W ∧ r ≤ W.loop.diameter}
  have hF : F.Finite := hS.2.2.1 r hr
  let f : ℕ → ST3.Loop := fun n => match S n with
    | none => L₀
    | some W => W.loop
  apply (hF.image f).subset
  rintro L ⟨⟨W, ⟨n, hn⟩, rfl⟩, hsize⟩
  exact ⟨n, ⟨W, hn, hsize⟩, by simp [f, hn]⟩

theorem graph_regular_of_valid {G : WallGraph}
    (hbase : Occurs G.ordinary G.base)
    (ho : ValidSystem false G.ordinary) (he : ValidSystem true G.shifted) :
    (∀ L, G.vertex L → L.IsSimple) ∧
      ∀ r > 0, {L | G.vertex L ∧ r ≤ L.diameter}.Finite := by
  constructor
  · intro L hL
    rcases vertex_occurs hbase hL with ⟨W, hW, rfl⟩ | ⟨W, hW, rfl⟩
    · exact (ho.1 W hW).1.1
    · exact (he.1 W hW).1.1
  · intro r hr
    apply ((validSystem_large_loops ho G.base.loop hr).union
      (validSystem_large_loops he G.base.loop hr)).subset
    intro L hL
    exact (vertex_occurs hbase hL.1).elim
      (fun h => Or.inl ⟨h, hL.2⟩) (fun h => Or.inr ⟨h, hL.2⟩)

theorem L6_9_regular_of (h : CriticalFK.S10.P6_1) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls false J) W → ∀ s : Side,
      (∀ L, (graphAt J W s).vertex L → L.IsSimple) ∧
        ∀ r > 0, {L | (graphAt J W s).vertex L ∧ r ≤ L.diameter}.Finite := by
  filter_upwards [h.2.2.2.1] with J hJ
  intro W hW s
  exact graph_regular_of_valid hW (hJ.2.2 false) (hJ.2.2 true)

end CriticalFK.P215
