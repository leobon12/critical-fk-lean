import CriticalFK.P221AtlasReadouts
import CriticalFK.P221Assembly

/-! All remaining deterministic assembly, with the actual graph/caller
identification stated separately from the hypotheses of the requested steps. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

structure CallerGraphReadout (S : WallSystem) (root : ℕ) (C : UnroutedCaller) : Prop where
  reads : RawDirichletReads C.node
  component : ∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
    connectedComponentIn (callerGraphLevel S root C 0) x
  stages : ∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
    (points C.node.domain \ callerGraphLevel S root C ⟨k.val + 1, by omega⟩)
  drawing : ∀ n, (pt ⁻¹' fullWallBall S root (C.depth + n)) ∩ points C.node.domain =
    rawDrawing C.node.domain C.node.mean C.node.field n ∩ points C.node.domain

theorem CallerGraphReadout.disjoint {S : WallSystem} {root : ℕ} {C : UnroutedCaller}
    (h : CallerGraphReadout S root C) :
    Disjoint (points C.node.domain) (pt ⁻¹' fullWallBall S root C.depth) := by
  obtain ⟨x, _, he⟩ := h.component
  apply disjoint_left.mpr
  intro y hy hyB
  rw [he] at hy
  exact connectedComponentIn_subset _ _ hy hyB

theorem histories_of_localShields {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {U : Window}
    (hS : LocalShields d J roots K U)
    (hf : ∀ s t, P220.Follows (onSphere U)
      (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hc : ∀ s C, CanonicalCaller d (J s) (roots s) C →
      CallerGraphReadout (comparisonWalls (J s)) (roots s) C) :
    ∀ z ∈ K, FiniteHistoryAt d J roots U z := by
  intro z hz
  rcases hS z hz with ⟨C, hC, hcommon⟩ | ⟨V, B, shields, hshield, _⟩
  · have hr (s : ℕ) := hc s (C s) (hC s).1
    exact finiteHistoryAt_internal hd C (hC 0).2.1
      (subset_closure.trans (hC 0).2.2) hcommon (fun s => (hr s).reads)
      (fun s => (hr s).disjoint) (fun s => (hr s).drawing)
  · exact finiteHistoryAt_shield hd hshield hf

theorem finiteCallerPatterns_of_graph_readouts {d : DepthReader} (hd : IsGraphDepth d)
    {J : ExtensionArray} {roots : ℕ → ℕ} {K : Set ℂ} {U : Window}
    (hK : IsCompact K) (hS : LocalShields d J roots K U)
    (hf : ∀ s t, P220.Follows (onSphere U)
      (comparisonWalls (J s)) (comparisonWalls (J t)))
    (hJ : ∀ s, WallNullFamily (comparisonWalls (J s)))
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome)
    (hp : ∀ s, GraphPassages (comparisonWalls (J s)) (roots s))
    (hc : ∀ s C, CanonicalCaller d (J s) (roots s) C →
      CallerGraphReadout (comparisonWalls (J s)) (roots s) C)
    (hl : ∀ s C, CanonicalCaller d (J s) (roots s) C → ∃ h : PlaneField,
      IsRealLift (J s) h ∧ C.node.field = restrictField C.node.domain h)
    (hlocal : ∀ s t, localField U (J s) = localField U (J t)) :
    FiniteCallerPatterns d J roots K U := by
  obtain ⟨A⟩ := historyAtlas_exists d J roots K U hK (histories_of_localShields hd hS hf hc)
  let V := A.unionWindow 1
  let T := {t : ℕ × UnroutedCaller // CanonicalCaller d (J t.1) (roots t.1) t.2 ∧
    CrossingCaller t.2 (points V) (points U)}
  let C (t : T) := t.val.2
  let copy (t : T) := t.val.1
  have hC (t : T) := hc (copy t) (C t) t.property.1
  have he (t : T) : ∃ h : PlaneField, IsRealLift (J (copy t)) h ∧
      (C t).node.field = restrictField (C t).node.domain h :=
    hl (copy t) (C t) t.property.1
  choose h hlift hfield using he
  apply finiteCallerPatterns_of_finite_range d J roots K U V A.union_cover
    (A.union_closure (by norm_num)) A.origins A.origins_valid
  exact finite_patterns_from_atlas hd A hJ hm hr hp C copy
    (fun t => (hC t).component) (fun t => (hC t).stages)
    (fun t => t.property.2.2.2) h hlocal hlift hfield (fun t => (hC t).reads)

end CriticalFK.P221
