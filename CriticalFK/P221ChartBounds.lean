import CriticalFK.P221ChartMesh

/-! The chart-depth mask in `restrictCaller` asks for a bound only when
both the domain and an actual operation meet the chart. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

def callerOperation (C : UnroutedCaller) : Set ℂ :=
  frontier (points C.node.domain) ∪ stageTrace C 0 ∪ stageTrace C 1

theorem frontier_component_subset_compl {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {G : Set X} (hG : IsOpen G) {x : X} (hx : x ∈ G) :
    frontier (connectedComponentIn G x) ⊆ Gᶜ := by
  intro y hy hyG
  apply hy.2
  rw [hG.connectedComponentIn.interior_eq]
  exact closure_component_inter_subset G hx ⟨hy.1, hyG⟩

theorem callerOperation_subset_ball (S : WallSystem) (root : ℕ)
    (C : UnroutedCaller)
    (hclosed : IsClosed (fullWallBall S root C.depth))
    (hD : ∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
      connectedComponentIn (callerGraphLevel S root C 0) x)
    (hT : ∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
      (points C.node.domain \ callerGraphLevel S root C ⟨k.val + 1, by omega⟩)) :
    callerOperation C ⊆ pt ⁻¹' fullWallBall S root (C.depth + 2) := by
  obtain ⟨x, hx, hD⟩ := hD
  have hxG : x ∈ callerGraphLevel S root C 0 :=
    connectedComponentIn_subset _ _ (hD ▸ hx)
  have ho : IsOpen (callerGraphLevel S root C 0) :=
    (hclosed.preimage OnePoint.continuous_coe).isOpen_compl
  have hf : frontier (points C.node.domain) ⊆
      pt ⁻¹' fullWallBall S root (C.depth + 2) := by
    rw [hD]
    intro y hy
    have hm := frontier_component_subset_compl ho hxG hy
    simp only [callerGraphLevel, Fin.val_zero, Nat.add_zero, compl_compl] at hm
    exact fullWallBall_mono S root (by omega) hm
  have ht (k : Fin 2) : stageTrace C k ⊆
      pt ⁻¹' fullWallBall S root (C.depth + 2) := by
    rw [hT]
    apply union_subset hf
    intro y hy
    have hm : pt y ∈ fullWallBall S root (C.depth + (k.val + 1)) := by
      simpa only [callerGraphLevel, mem_compl_iff, mem_preimage, not_not] using hy.2
    exact fullWallBall_mono S root (by omega) hm
  exact union_subset (union_subset hf (ht 0)) (ht 1)

theorem caller_relativeDepth_lower {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (root : ℕ) (C : UnroutedCaller) (origin lower : ℤ)
    (O : Set ℂ)
    (he : ∀ n < lower, (pt ⁻¹' wallSublevel d J root origin n) ∩ O = ∅)
    (hop : callerOperation C ⊆ pt ⁻¹' fullWallBall (comparisonWalls J) root
      (C.depth + 2))
    (huse : (callerOperation C ∩ O).Nonempty) :
    lower - 2 ≤ (C.depth : ℤ) - origin := by
  by_contra hn
  have hn' : (((C.depth + 2 : ℕ) : ℤ) - origin) < lower := by omega
  obtain ⟨x, hx, hxO⟩ := huse
  have hh := he _ hn'
  rw [wallSublevel_eq_fullWallBall hd] at hh
  exact Set.notMem_empty x (hh ▸ ⟨hop hx, hxO⟩)

theorem caller_relativeDepth_upper {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (s : ℕ) (C : UnroutedCaller) (K O U : Set ℂ) (N : ℤ)
    (hOU : O ⊆ U)
    (hm : ∀ n ≥ N, ∀ x ∈ relativeGraphOpen d J roots origins s n ∩ K,
      closure (connectedComponentIn (relativeGraphOpen d J roots origins s n) x) ⊆ O)
    (hD : ∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
      connectedComponentIn (callerGraphLevel (comparisonWalls (J s)) (roots s) C 0) x)
    (huse : (points C.node.domain ∩ K).Nonempty)
    (hcross : ¬ closure (points C.node.domain) ⊆ U) :
    (C.depth : ℤ) - origins s < N := by
  by_contra hn
  obtain ⟨x, hx, hD⟩ := hD
  obtain ⟨y, hy, hyK⟩ := huse
  have he : relativeGraphOpen d J roots origins s ((C.depth : ℤ) - origins s) =
      callerGraphLevel (comparisonWalls (J s)) (roots s) C 0 := by
    simp only [relativeGraphOpen, wallSublevel_eq_fullWallBall hd, callerGraphLevel,
      Fin.val_zero, Nat.add_zero]
  have hyc := hD ▸ hy
  have hyG := connectedComponentIn_subset _ _ hyc
  have hm' := hm _ (le_of_not_gt hn) y ⟨he.symm ▸ hyG, hyK⟩
  rw [he, ← connectedComponentIn_eq hyc, ← hD] at hm'
  exact hcross (hm'.trans hOU)

/-- Whole local histories first give simultaneous cutoffs. They then bound
every used caller chart, jointly over copies and arbitrary caller choices. -/
theorem used_chart_depth_bounds {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (hJ : ∀ s, WallNullFamily (comparisonWalls (J s)))
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome)
    (z : ℂ) (r t : ℝ) (hrt : r < t) (U : Set ℂ) (hU : ball z t ⊆ U)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ ball z t)).Finite) :
    ∃ lower upper : ℤ, ∀ s C,
      (∃ x, x ∈ points C.node.domain ∧ points C.node.domain =
        connectedComponentIn (callerGraphLevel (comparisonWalls (J s)) (roots s) C 0) x) →
      (∀ k : Fin 2, stageTrace C k = frontier (points C.node.domain) ∪
        (points C.node.domain \ callerGraphLevel (comparisonWalls (J s)) (roots s) C
          ⟨k.val + 1, by omega⟩)) →
      (callerOperation C ∩ closedBall z r).Nonempty →
      (points C.node.domain ∩ closedBall z r).Nonempty →
      ¬ closure (points C.node.domain) ⊆ U →
      lower ≤ (C.depth : ℤ) - origins s ∧ (C.depth : ℤ) - origins s ≤ upper := by
  obtain ⟨lo, hlo⟩ := local_wall_histories_empty_below d J roots origins (ball z t) hf
  obtain ⟨hi, hhi⟩ := uniform_relativeGraphOpen_mesh hd J roots origins hJ hm hr z r t hrt hf
  refine ⟨lo - 2, hi - 1, ?_⟩
  intro s C hD hT hop hdom hcross
  have hl := caller_relativeDepth_lower hd (J s) (roots s) C (origins s) lo
    (ball z t) (hlo s)
    (callerOperation_subset_ball _ _ C (fullWallBall_closed _ (hJ s) _ _) hD hT)
    (hop.mono (inter_subset_inter_right _ (closedBall_subset_ball hrt)))
  have hu := caller_relativeDepth_upper hd J roots origins s C (closedBall z r)
    (ball z t) U hi hU (hhi s) hD hdom hcross
  exact ⟨hl, by omega⟩

end CriticalFK.P221
