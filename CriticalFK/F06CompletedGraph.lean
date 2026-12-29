import CriticalFK.F06VertexStars
import CriticalFK.F06SpokeBridge
import CriticalFK.F06GraphAssembly

/-! # Completing disjoint edge bridges to an embedded graph -/

namespace CriticalFK.F06

open Set Metric Topology Function MoT.Top.Moore MoT.Pf.S01_M4

/-- Insert radial vertex stars into a family of disjoint bridges. The completed edges
are embedded arcs, contain exactly their two vertices, and distinct edges meet only at
vertices. The construction retains the disk-and-tube containment of every edge. -/
theorem complete_bridge_graph {X V E : Type*} [TopologicalSpace X] [T2Space X]
    (ψ : V → ℂ → X) (r : V → ℝ) (hψ : ∀ v, IsOpenEmbedding (ψ v)) (hr : ∀ v, 0 < r v)
    (hd : Pairwise (fun v w => Disjoint (ψ v '' closedBall 0 (r v))
      (ψ w '' closedBall 0 (r w))))
    (s t : E → V) (hst : ∀ e, s e ≠ t e) (C : E → Set X) (a b : E → X)
    (hC : ∀ e, IsArc (C e) (a e) (b e))
    (ha : ∀ e, a e ∈ frontier (ψ (s e) '' closedBall 0 (r (s e))))
    (hb : ∀ e, b e ∈ frontier (ψ (t e) '' closedBall 0 (r (t e))))
    (hoff : ∀ e v, Disjoint (C e) (interior (ψ v '' closedBall 0 (r v))))
    (hCC : Pairwise (fun e f => Disjoint (C e) (C f))) :
    ∃ R : E → Set X,
      (∀ e, IsArc (R e) (ψ (s e) 0) (ψ (t e) 0) ∧
        R e ⊆ (ψ (s e) '' closedBall 0 (r (s e)) ∪ C e) ∪
          ψ (t e) '' closedBall 0 (r (t e))) ∧
      (∀ e v, ψ v 0 ∈ R e ↔ v = s e ∨ v = t e) ∧
      (∀ e f, e ≠ f → R e ∩ R f ⊆ range (fun v => ψ v 0)) := by
  let v : E × Bool → V := fun i => if i.2 then t i.1 else s i.1
  let q : E × Bool → X := fun i => if i.2 then b i.1 else a i.1
  have hq : Injective q := bridge_endpoints_injective C a b hC hCC
  have hbd : ∀ i, q i ∈ frontier (ψ (v i) '' closedBall 0 (r (v i))) := by
    rintro ⟨e, u⟩
    cases u
    · exact ha e
    · exact hb e
  obtain ⟨S, hS, hSS⟩ := vertex_stars ψ r hψ hr hd v q hq hbd
  have hSC : ∀ i, S i ∩ C i.1 ⊆ {q i} := fun i =>
    spoke_bridge_inter (hS i).2.2 (hoff i.1 (v i))
  have hqC : ∀ i, q i ∈ C i.1 := by
    rintro ⟨e, u⟩
    cases u
    · exact (ends_mem_of_isArc (hC e)).1
    · exact (ends_mem_of_isArc (hC e)).2
  have hSC' : ∀ i e, i.1 ≠ e → Disjoint (S i) (C e) := fun i e hi =>
    spoke_other_bridge_disjoint (fun i => ψ (v i) '' closedBall 0 (r (v i))) S C q Prod.fst
      (fun i => (hS i).2.2) (fun e i => hoff e (v i)) hqC hCC hi
  have hp : Injective (fun v => ψ v 0) := disk_centers_injective ψ r (fun v => (hr v).le) hd
  have hR : ∀ e, IsArc (assembledEdge S C e) (ψ (s e) 0) (ψ (t e) 0) := fun e =>
    assembledEdge_arc (fun v => ψ v 0) v q S C hp hst (fun i => (hS i).1) hC hSC hSS e
  have hpInt : ∀ w, ψ w 0 ∈ interior (ψ w '' closedBall 0 (r w)) := by
    intro w
    rw [interior_embedded_closedBall (hψ w) (hr w)]
    exact mem_image_of_mem (ψ w) (mem_ball_self (hr w))
  refine ⟨assembledEdge S C, fun e => ⟨hR e, ?_⟩, ?_,
    fun e f hef => assembledEdge_inter_vertices (fun v => ψ v 0) v S C hSS hSC' hCC hef⟩
  · exact union_subset_union (union_subset_union (hS (e, false)).2.1 subset_rfl)
      (hS (e, true)).2.1
  · intro e w
    constructor
    · intro hw
      have key : ∀ i, ψ w 0 ∈ S i → w = v i := by
        intro i hi
        by_contra hwi
        exact disjoint_left.1 (hd hwi) (interior_subset (hpInt w)) ((hS i).2.1 hi)
      rcases hw with (hw | hw) | hw
      · exact Or.inl (key (e, false) hw)
      · exact (disjoint_left.1 (hoff e w) hw (hpInt w)).elim
      · exact Or.inr (key (e, true) hw)
    · rintro (rfl | rfl)
      · exact (ends_mem_of_isArc (hR e)).1
      · exact (ends_mem_of_isArc (hR e)).2

end CriticalFK.F06
