import CriticalFK.F06NetworkMatching
import MoT.Pf.S01_M10

/-! # Assembling an edge matching into a matching of indexed faces -/

namespace CriticalFK.F06

open Set Function MoT.Top.Moore MoT.Pf.S01_M10

theorem match_indexed_faces {X Y F E : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (T : Tiling X) (S : Tiling Y) (W : F → Set X) (U : F → Set Y)
    (hW : Injective W) (hU : Injective U) (hTF : T.faces = range W) (hSF : S.faces = range U)
    (R : E → Set X) (A : E → Set Y) (B : F → Set E)
    (hWbd : ∀ f, frontier (W f) = ⋃ e ∈ B f, R e)
    (hUbd : ∀ f, frontier (U f) = ⋃ e ∈ B f, A e)
    (g : X → Y) (hc : ContinuousOn g (⋃ e, R e)) (hi : InjOn g (⋃ e, R e))
    (hg : ∀ e, g '' R e = A e) :
    ∃ m : Match T S, m.g = g ∧ ∀ f, m.σ (W f) = U f := by
  classical
  have hF : Nonempty F := by
    obtain ⟨Z, hZ⟩ := T.two.nonempty
    obtain ⟨f, -⟩ := hTF ▸ hZ
    exact ⟨f⟩
  let σ : Set X → Set Y := fun Z => U (invFun W Z)
  have hσ : ∀ f, σ (W f) = U f := fun f => congrArg U (leftInverse_invFun hW f)
  have hgraph : T.graph ⊆ ⋃ e, R e := by
    intro x hx
    obtain ⟨Z, hZ, hxZ⟩ := mem_iUnion₂.1 hx
    obtain ⟨f, rfl⟩ := hTF ▸ hZ
    rw [hWbd] at hxZ
    obtain ⟨e, -, he⟩ := mem_iUnion₂.1 hxZ
    exact mem_iUnion.2 ⟨e, he⟩
  refine ⟨{
    σ := σ
    g := g
    bij := ?_
    cont := hc.mono hgraph
    inj := hi.mono hgraph
    bdry := ?_ }, rfl, hσ⟩
  · rw [hTF, hSF]
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨f, rfl⟩
      exact ⟨f, (hσ f).symm⟩
    · rintro _ ⟨f, rfl⟩ _ ⟨j, rfl⟩ hfj
      rw [hσ f, hσ j] at hfj
      exact congrArg W (hU hfj)
    · rintro _ ⟨f, rfl⟩
      exact ⟨W f, mem_range_self f, hσ f⟩
  · rintro Z hZ
    obtain ⟨f, rfl⟩ := hTF ▸ hZ
    rw [hσ, hWbd, hUbd]
    simp only [image_iUnion, hg]

/-- Closed-face control becomes precisely the control required by the final extension
lemma. The resulting stage is suitable for all later refinements. -/
theorem stage_of_indexed_control {X Y F : Type*} [TopologicalSpace X] [MetricSpace Y]
    (T : Tiling X) (S : Tiling Y) (W : F → Set X) (U : F → Set Y)
    (hTF : T.faces = range W) (m : Match T S) (hσ : ∀ f, m.σ (W f) = U f)
    (G : X → Y) {ε : ℝ}
    (hcontrol : ∀ f x y, x ∈ closure (W f) → y ∈ closure (U f) → dist y (G x) < ε) :
    ∃ a : Stage X Y, ∀ x y, (x,y) ∈ a.near → dist y (G x) < ε := by
  refine ⟨⟨T, S, m⟩, fun x y hxy => ?_⟩
  obtain ⟨Z, hZ, hx, hy⟩ := mem_iUnion₂.1 hxy
  obtain ⟨f, rfl⟩ := hTF ▸ hZ
  rw [hσ] at hy
  exact hcontrol f x y hx hy

end CriticalFK.F06
