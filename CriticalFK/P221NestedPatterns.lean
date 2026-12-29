import CriticalFK.P221NestedReadouts
import CriticalFK.P221ExteriorLabels
import CriticalFK.P221DepthLists

/-! Assembly of exact restricted patterns from three local complementary
levels. The still-needed wall-depth identification is an explicit premise. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem finite_stage_complements_of_nested {T : Type*}
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (B O : Window)
    (hBO : B ≤ O)
    (hT : ∀ t (k : Fin 2), stageTrace (C t) k =
      frontier (points (C t).node.domain) ∪
        (points (C t).node.domain \ G t ⟨k.val + 1, by omega⟩))
    (hlocal : (range (fun t k => G t k ∩ points O)).Finite)
    (hdom : (range (fun t => points (C t).node.domain ∩ points B)).Finite) :
    (range (fun t k => (points (C t).node.domain \ stageTrace (C t) k) ∩ points B)).Finite := by
  let read (p : Set ℂ × (Fin 3 → Set ℂ)) (k : Fin 2) :=
    p.1 ∩ p.2 ⟨k.val + 1, by omega⟩
  apply ((hdom.prod hlocal).image read).subset
  rintro _ ⟨t, rfl⟩
  refine ⟨(_, _), ⟨⟨t, rfl⟩, ⟨t, rfl⟩⟩, funext fun k => ?_⟩
  dsimp only [read]
  rw [stage_complement_of_nested (C t) (G t) (hT t) k]
  ext z
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩,
    fun h => ⟨⟨h.1.1, h.2⟩, h.1.2, hBO h.2⟩⟩

/-- Geometry, full rational label functions, connectivity groupings, and
masked chart-relative depths are assembled over the same index type. -/
theorem finite_patterns_of_nested_complements {T : Type*}
    (C : T → UnroutedCaller) (G : T → Fin 3 → Set ℂ) (x : T → ℂ)
    (V B O U : Window) (hVB : V ≤ B) (hBO : B ≤ O) (hBU : B ≤ U)
    (hB : Bornology.IsBounded (points B))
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
        {y ∈ A ∩ points V | ¬ closure (connectedComponentIn A y) ⊆ points B}).Finite)
    (J : T → AuxiliaryField) (h : T → PlaneField)
    (hlocalField : ∀ s t, localField U (J s) = localField U (J t))
    (hlift : ∀ t, IsRealLift (J t) (h t))
    (hfield : ∀ t, (C t).node.field = restrictField (C t).node.domain (h t))
    (hN : ∀ t, RawDirichletReads (C t).node)
    (hne : ∀ t, (points (C t).node.domain).Nonempty)
    (origins : T → DepthOrigins) (charts : List Window)
    (hcharts : ∀ t, (origins t).map Prod.fst = charts)
    (lower upper : Window → ℤ)
    (hbound : ∀ t e, e ∈ origins t →
      ((frontier (points (C t).node.domain) ∪ stageTrace (C t) 0 ∪
        stageTrace (C t) 1) ∩ points e.1).Nonempty →
      (points (C t).node.domain ∩ points e.1).Nonempty →
      lower e.1 ≤ ((C t).depth : ℤ) - e.2 ∧
        ((C t).depth : ℤ) - e.2 ≤ upper e.1) :
    (range (fun t => restrictCaller (C t) V (origins t))).Finite := by
  obtain ⟨hd, ht, hg⟩ := finite_geometry_of_nested_complements
    C G x V B O hVB hBO hG hmono hD hT hlocal hcross hpassD hpassG
  have hcomp := finite_stage_complements_of_nested C G B O hBO hT hlocal hd
  have hp : ∀ t k, let A := (points (C t).node.domain \ stageTrace (C t) k) ∩ points B
      (connectedComponentIn A ''
        {y ∈ A ∩ points V | ¬ closure (connectedComponentIn A y) ⊆ points B}).Finite := by
    intro t k
    dsimp only
    rw [stage_complement_of_nested (C t) (G t) (hT t) k, hD t]
    exact finite_passages_cut_by_ancestor (G t 0) (G t ⟨k.val + 1, by omega⟩)
      (points V) (points B) (hmono t k) (x t) (hpassG t k)
  have hl := finite_labels_of_dirichletReaders C V B U hVB hBU hB J h
    hlocalField hlift hfield hN hne (fun t => stageDirichletReadable_of_raw (C t) (hN t))
    hcomp hp
  exact finite_restricted_callers C V B hVB origins hd ht hl hg
    (finite_relativeDepths_of_chart_bounds C V origins charts hcharts lower upper hbound)

end CriticalFK.P221
