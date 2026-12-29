import CriticalFK.P221Barriers
import CriticalFK.P221PatternAssembly

/-! Recovering exact domains, both traces and exterior groupings from three
nested complementary sets. This is a deterministic assembly: the hypotheses
identifying these sets with wall-depth readouts remain explicit. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem component_cut_by_ancestor {X : Type*} [TopologicalSpace X]
    (G H O : Set X) (hHG : H ⊆ G) (x : X) {y : X}
    (hy : y ∈ (connectedComponentIn G x ∩ H) ∩ O) :
    connectedComponentIn ((connectedComponentIn G x ∩ H) ∩ O) y =
      connectedComponentIn (H ∩ O) y := by
  have hsub : connectedComponentIn (H ∩ O) y ⊆ connectedComponentIn G x := by
    rw [connectedComponentIn_eq hy.1.1]
    exact connectedComponentIn_mono y (inter_subset_left.trans hHG)
  apply subset_antisymm
  · exact connectedComponentIn_mono y (fun _ hz => ⟨hz.1.2, hz.2⟩)
  · have hym : y ∈ connectedComponentIn (H ∩ O) y :=
      mem_connectedComponentIn ⟨hy.1.2, hy.2⟩
    apply isPreconnected_connectedComponentIn.subset_connectedComponentIn hym
    intro z hz
    have hz' := connectedComponentIn_subset (H ∩ O) y hz
    exact ⟨⟨hsub hz, hz'.1⟩, hz'.2⟩

theorem finite_passages_cut_by_ancestor {X : Type*} [TopologicalSpace X]
    (G H V O : Set X) (hHG : H ⊆ G) (x : X)
    (hf : (connectedComponentIn (H ∩ O) ''
      {y ∈ (H ∩ O) ∩ V | ¬ closure (connectedComponentIn (H ∩ O) y) ⊆ O}).Finite) :
    let A := (connectedComponentIn G x ∩ H) ∩ O
    (connectedComponentIn A ''
      {y ∈ A ∩ V | ¬ closure (connectedComponentIn A y) ⊆ O}).Finite := by
  apply hf.subset
  rintro _ ⟨y, ⟨⟨hy, hyV⟩, hc⟩, rfl⟩
  have he := component_cut_by_ancestor G H O hHG x hy
  rw [he] at hc ⊢
  exact ⟨y, ⟨⟨⟨hy.1.2, hy.2⟩, hyV⟩, hc⟩, rfl⟩

theorem stage_complement_of_nested (C : UnroutedCaller)
    (G : Fin 3 → Set ℂ)
    (hT : ∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ G ⟨k.val + 1, by omega⟩)) (k : Fin 2) :
    points C.node.domain \ stageTrace C k =
      points C.node.domain ∩ G ⟨k.val + 1, by omega⟩ := by
  rw [hT k]
  ext z
  constructor
  · rintro ⟨hzD, hzT⟩
    exact ⟨hzD, by by_contra hzG; exact hzT (Or.inr ⟨hzD, hzG⟩)⟩
  · rintro ⟨hzD, hzG⟩
    refine ⟨hzD, ?_⟩
    rintro (hzf | hz)
    · exact hzf.2 (C.node.domain.isOpen.interior_eq.symm ▸ hzD)
    · exact hz.2 hzG

/-- Joint finite alternatives for the three levels and finite passages give
the actual geometry read by S11. A finite number of scalar label values is
not substituted for finiteness of the whole label functions. -/
theorem finite_geometry_of_nested_complements {T : Type*}
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (x : T → ℂ)
    (V B O : Window) (hVB : points V ⊆ points B) (hBO : points B ⊆ points O)
    (hG : ∀ t k, IsOpen (G t k))
    (hmono : ∀ t (k : Fin 2), G t ⟨k.val + 1, by omega⟩ ⊆ G t 0)
    (hD : ∀ t, points (C t).node.domain = connectedComponentIn (G t 0) (x t))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k =
      frontier (points (C t).node.domain) ∪
        (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hlocal : (range (fun t k => G t k ∩ points O)).Finite)
    (hcross : ∀ t, ¬ closure (points (C t).node.domain) ⊆ points O)
    (hpassD : ∀ t, let A := G t 0 ∩ points O
      (connectedComponentIn A ''
        {y ∈ A ∩ points B | ¬ closure (connectedComponentIn A y) ⊆ points O}).Finite)
    (hpassG : ∀ t (k : Fin 2), let A := G t ⟨k.val + 1, by omega⟩ ∩ points B
      (connectedComponentIn A ''
        {y ∈ A ∩ points V | ¬ closure (connectedComponentIn A y) ⊆ points B}).Finite) :
    (range (fun t => points (C t).node.domain ∩ points B)).Finite ∧
    (range (fun t k => stageTrace (C t) k ∩ points V)).Finite ∧
    (range (fun t => componentGrouping (C t) V)).Finite := by
  have hzero : (range (fun t => G t 0 ∩ points O)).Finite := by
    apply (hlocal.image (fun f : Fin 3 → Set ℂ => f 0)).subset
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  have hdom : (range (fun t => points (C t).node.domain ∩ points B)).Finite := by
    simp only [hD]
    exact finite_crossing_restrictions_of_finite_complements
      (points B) (points O) hBO (fun t => G t 0) x
      (fun t => (hG t 0).inter O.isOpen) hzero
      (fun t => (hD t) ▸ hcross t) hpassD
  have hlevels : (range (fun t (k : Fin 2) =>
      G t ⟨k.val + 1, by omega⟩ ∩ points B)).Finite := by
    apply (hlocal.image (fun f : Fin 3 → Set ℂ =>
      fun k : Fin 2 => f ⟨k.val + 1, by omega⟩ ∩ points B)).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨_, ⟨t, rfl⟩, funext fun k => ?_⟩
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, hBO hz.2⟩, hz.2⟩⟩
  have htrace : (range (fun t k => stageTrace (C t) k ∩ points V)).Finite := by
    let read (p : Set ℂ × (Fin 2 → Set ℂ)) (k : Fin 2) :=
      (frontier p.1 ∩ points V) ∪ ((p.1 \ p.2 k) ∩ points V)
    apply ((hdom.prod hlevels).image read).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨(_, _), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, funext fun k => ?_⟩
    dsimp only [read]
    rw [← frontier_restrict_buffer (points (C t).node.domain)
      (points V) (points B) B.isOpen hVB, hT t k, union_inter_distrib_right]
    congr 1
    ext z
    constructor
    · rintro ⟨⟨⟨hzD, _⟩, hzG⟩, hzV⟩
      exact ⟨⟨hzD, fun h => hzG ⟨h, hVB hzV⟩⟩, hzV⟩
    · rintro ⟨⟨hzD, hzG⟩, hzV⟩
      exact ⟨⟨⟨hzD, hVB hzV⟩, fun h => hzG h.1⟩, hzV⟩
  have hcomp : (range (fun t k =>
      (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite := by
    apply ((hdom.prod hlevels).image
      (fun p : Set ℂ × (Fin 2 → Set ℂ) => fun k => p.1 ∩ p.2 k)).subset
    rintro _ ⟨t, rfl⟩
    refine ⟨(_, _), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, funext fun k => ?_⟩
    dsimp only
    rw [stage_complement_of_nested (C t) (G t) (hT t) k]
    ext z
    exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
      fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, h.2⟩⟩
  refine ⟨hdom, htrace, finite_groupings_of_finite_local_complements C V B hVB hcomp ?_⟩
  intro t k
  dsimp only
  rw [stage_complement_of_nested (C t) (G t) (hT t) k, hD t]
  exact finite_passages_cut_by_ancestor (G t 0) (G t ⟨k.val + 1, by omega⟩)
    (points V) (points B) (hmono t k) (x t) (hpassG t k)

end CriticalFK.P221
