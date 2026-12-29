import CriticalFK.P221PatchAssembly

/-! Exact caller records from a finite buffered atlas. All finiteness
premises refer to the same family of copies and callers. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem finite_geometry_of_patches {I T : Type*} [Finite I]
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (x : T → ℂ)
    (V B O : I → Window) (hVB : ∀ i, V i ≤ B i) (hBO : ∀ i, B i ≤ O i)
    (hO : ∀ i, IsPreconnected (points (O i)))
    (hG : ∀ t k, IsOpen (G t k))
    (hmono : ∀ t (k : Fin 2), G t ⟨k.val + 1, by omega⟩ ⊆ G t 0)
    (hD : ∀ t, points (C t).node.domain = connectedComponentIn (G t 0) (x t))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k =
      frontier (points (C t).node.domain) ∪
        (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hlocal : ∀ i, (range (fun t : {t // UsesChart (C t) (points (O i))} =>
      fun k => G t.val k ∩ points (O i))).Finite)
    (hcross : ∀ t i, ¬ closure (points (C t).node.domain) ⊆ points (O i))
    (hpassD : ∀ t i, let A := G t 0 ∩ points (O i)
      (connectedComponentIn A ''
        {y ∈ A ∩ points (B i) |
          ¬ closure (connectedComponentIn A y) ⊆ points (O i)}).Finite)
    (hpassG : ∀ t i (k : Fin 2), let A := G t ⟨k.val + 1, by omega⟩ ∩ points (B i)
      (connectedComponentIn A ''
        {y ∈ A ∩ points (V i) |
          ¬ closure (connectedComponentIn A y) ⊆ points (B i)}).Finite) :
    (range (fun t => points (C t).node.domain ∩ ⋃ i, points (B i))).Finite ∧
    (range (fun t k => stageTrace (C t) k ∩ ⋃ i, points (V i))).Finite ∧
    (range (fun t k => (points (C t).node.domain \ stageTrace (C t) k) ∩
      ⋃ i, points (B i))).Finite := by
  have hf (i : I) := finite_geometry_with_unused_charts C G x
    (V i) (B i) (O i) (hVB i) (hBO i) (hO i) hG hmono hD hT (hlocal i)
    (fun t => hcross t i) (fun t => hpassD t i) (fun t => hpassG t i)
  exact ⟨finite_restrictions_union _ _ (fun i => (hf i).1),
    finite_function_restrictions_union _ _ (fun i => (hf i).2.1),
    finite_function_restrictions_union _ _ (fun i => (hf i).2.2)⟩

theorem finite_stage_passages_of_patches {I T : Type*} [Finite I]
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (x : T → ℂ)
    (V B : I → Window) (hVB : ∀ i, V i ≤ B i)
    (hmono : ∀ t (k : Fin 2), G t ⟨k.val + 1, by omega⟩ ⊆ G t 0)
    (hD : ∀ t, points (C t).node.domain = connectedComponentIn (G t 0) (x t))
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k =
      frontier (points (C t).node.domain) ∪
        (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hpassG : ∀ t i (k : Fin 2), let A := G t ⟨k.val + 1, by omega⟩ ∩ points (B i)
      (connectedComponentIn A ''
        {y ∈ A ∩ points (V i) |
          ¬ closure (connectedComponentIn A y) ⊆ points (B i)}).Finite) :
    ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ (⋃ i, points (B i));
      (connectedComponentIn A ''
        {y ∈ A ∩ ⋃ i, points (V i) |
          ¬ closure (connectedComponentIn A y) ⊆ ⋃ i, points (B i)}).Finite := by
  intro t k
  apply finite_external_passages_union _ _ _ hVB
  · intro i
    exact ((C t).node.domain.isOpen.sdiff isClosed_closure).inter (B i).isOpen
  · intro i
    rw [stage_complement_of_nested (C t) (G t) (hT t) k, hD t]
    exact finite_passages_cut_by_ancestor (G t 0) (G t ⟨k.val + 1, by omega⟩)
      (points (V i)) (points (B i)) (hmono t k) (x t) (hpassG t i k)

/-- The finite atlas supplies domain, trace and passage data. The labels
and exterior connectivity are then assembled on the union buffer. -/
theorem finite_patterns_of_patch_readouts {I T : Type*} [Finite I]
    (C : T → UnroutedCaller) (V B : I → Window) (inner buffer U : Window)
    (hV : points inner = ⋃ i, points (V i))
    (hB : points buffer = ⋃ i, points (B i))
    (hVB : ∀ i, V i ≤ B i) (hBU : buffer ≤ U)
    (hbounded : Bornology.IsBounded (points buffer))
    (hdom : (range (fun t => points (C t).node.domain ∩ ⋃ i, points (B i))).Finite)
    (htrace : (range (fun t k => stageTrace (C t) k ∩ ⋃ i, points (V i))).Finite)
    (hcomp : (range (fun t k => (points (C t).node.domain \ stageTrace (C t) k) ∩
      ⋃ i, points (B i))).Finite)
    (hpass : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ (⋃ i, points (B i));
      (connectedComponentIn A ''
        {y ∈ A ∩ ⋃ i, points (V i) |
          ¬ closure (connectedComponentIn A y) ⊆ ⋃ i, points (B i)}).Finite)
    (J : T → AuxiliaryField) (h : T → PlaneField)
    (hlocalField : ∀ s t, localField U (J s) = localField U (J t))
    (hlift : ∀ t, IsRealLift (J t) (h t))
    (hfield : ∀ t, (C t).node.field = restrictField (C t).node.domain (h t))
    (hN : ∀ t, RawDirichletReads (C t).node)
    (hne : ∀ t, (points (C t).node.domain).Nonempty)
    (origins : T → DepthOrigins) (charts : List Window)
    (hcharts : ∀ t, (origins t).map Prod.fst = charts)
    (lower upper : Window → ℤ)
    (hbound : ∀ t e, e ∈ origins t → UsesChart (C t) (points e.1) →
      lower e.1 ≤ ((C t).depth : ℤ) - e.2 ∧
        ((C t).depth : ℤ) - e.2 ≤ upper e.1) :
    (range (fun t => restrictCaller (C t) inner (origins t))).Finite := by
  have hIB : points inner ⊆ points buffer := by
    rw [hV, hB]
    exact iUnion_mono fun i => hVB i
  rw [← hB] at hdom hcomp hpass
  rw [← hV] at htrace hpass
  have hg := finite_groupings_of_finite_local_complements C inner buffer hIB hcomp hpass
  have hl := finite_labels_of_dirichletReaders C inner buffer U hIB hBU hbounded J h
    hlocalField hlift hfield hN hne
    (fun t => stageDirichletReadable_of_raw (C t) (hN t)) hcomp hpass
  apply finite_restricted_callers C inner buffer hIB origins hdom htrace hl hg
  apply finite_relativeDepths_of_chart_bounds C inner origins charts hcharts lower upper
  intro t e he hop hdom
  exact hbound t e he ⟨hop, hdom⟩

end CriticalFK.P221
