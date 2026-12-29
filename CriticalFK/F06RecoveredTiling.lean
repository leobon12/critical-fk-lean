import CriticalFK.F06FiniteSeparation
import CriticalFK.F06JordanRecovery

/-! # Turning the recovered Jordan faces into a sphere tiling -/

namespace CriticalFK.F06

open Set Topology Function MoT.Top.Moore MoT.Pf.S01_M4

/-- Distinct recovered components of the same graph have disjoint interiors. -/
theorem graph_faces_disjoint {X : Type*} [TopologicalSpace X]
    {A B Γ : Set X} (hA : IsFace A) (hB : IsFace B)
    (hAf : frontier A ⊆ Γ) (hBf : frontier B ⊆ Γ)
    (hAΓ : Disjoint A Γ) (hBΓ : Disjoint B Γ) (hne : A ≠ B) : Disjoint A B := by
  apply disjoint_left.2
  intro x hxA hxB
  exact hne ((face_eq_graph_component hA hAf hAΓ hxA).trans
    (face_eq_graph_component hB hBf hBΓ hxB).symm)

/-- A finite family of distinct graph faces is a tiling once both sides of every
nonvertex point of the graph are covered. A finite vertex set cannot bound a missing
region on a sphere. -/
theorem tiling_of_recovered_faces {X F : Type*} [TopologicalSpace X] [Finite F] [Nontrivial F]
    (h : SphereLike X) (W : F → Set X) (hW : ∀ f, IsFace (W f)) (hi : Injective W)
    {Γ P : Set X} (hP : P.Finite) (hbd : ∀ f, frontier (W f) ⊆ Γ)
    (hoff : ∀ f, Disjoint (W f) Γ)
    (hlocal : Γ \ P ⊆ interior (⋃ f, closure (W f))) :
    ∃ T : Tiling X, T.faces = range W := by
  have := h.metrizable
  let := TopologicalSpace.metrizableSpaceMetric X
  let C := ⋃ f, closure (W f)
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun f => isClosed_closure
  have hWC : ∀ f, W f ⊆ C := fun f x hx => mem_iUnion.2 ⟨f, subset_closure hx⟩
  have hWint : ∀ f, W f ⊆ interior C := fun f => interior_maximal (hWC f) (hW f).1
  have hfront : frontier C ⊆ P := by
    intro x hx
    by_contra hxP
    have hxC : x ∈ C := hCc.closure_eq ▸ frontier_subset_closure hx
    obtain ⟨f, hxf⟩ := mem_iUnion.1 hxC
    have hxW : x ∉ W f := fun hxW => hx.2 (hWint f hxW)
    have hxΓ : x ∈ Γ := hbd f (by rw [(hW f).1.frontier_eq]; exact ⟨hxf, hxW⟩)
    exact hx.2 (hlocal ⟨hxΓ, hxP⟩)
  have hne : (interior C).Nonempty := by
    obtain ⟨f⟩ : Nonempty F := inferInstance
    exact (hW f).2.1.nonempty.mono (hWint f)
  have hcov : C = univ := closed_eq_univ_of_finite_frontier h hCc hne (hP.subset hfront)
  refine ⟨{
    faces := range W
    finite := finite_range W
    face := ?_
    disj := ?_
    cover := ?_
    two := ?_ }, rfl⟩
  · rintro _ ⟨f, rfl⟩
    exact hW f
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩ hfg
    exact graph_faces_disjoint (hW f) (hW g) (hbd f) (hbd g) (hoff f) (hoff g) hfg
  · have he : (⋃ Z ∈ range W, closure Z) = C := by
      ext x
      simp [C]
    exact he.trans hcov
  · obtain ⟨f, g, hfg⟩ := exists_pair_ne F
    exact ⟨W f, mem_range_self f, W g, mem_range_self g, hi.ne hfg⟩

end CriticalFK.F06
