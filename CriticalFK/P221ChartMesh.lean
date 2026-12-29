import CriticalFK.P221GlobalMesh
import CriticalFK.P221FiniteBallReadouts

/-! Lower and upper chart-relative cutoffs from a finite set of entire
local wall histories. Representatives are selected before any caller. -/
noncomputable section
open Set Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S10 S11

theorem wallSublevel_empty_of_negative (d : DepthReader) (J : AuxiliaryField)
    (root : ℕ) (origin n : ℤ) (hn : origin + n < 0) :
    wallSublevel d J root origin n = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨i, ⟨_, hi⟩, _⟩ := mem_iUnion₂.mp hz
  have : (0 : ℤ) ≤ (d (comparisonWalls J) root i).toNat := Int.natCast_nonneg _
  omega

theorem wallSublevel_eq_nat {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (root : ℕ) (origin n : ℤ) (hn : 0 ≤ origin + n) :
    wallSublevel d J root origin n =
      fullWallBall (comparisonWalls J) root (origin + n).toNat := by
  have he : (((origin + n).toNat : ℕ) : ℤ) - origin = n := by
    rw [Int.toNat_of_nonneg hn]; omega
  calc
    wallSublevel d J root origin n =
        wallSublevel d J root origin (↑(origin + n).toNat - origin) :=
      congrArg (wallSublevel d J root origin) he.symm
    _ = fullWallBall (comparisonWalls J) root (origin + n).toNat :=
      wallSublevel_eq_fullWallBall hd J root (origin + n).toNat origin

theorem wallSublevel_closed {d : DepthReader} (hd : IsGraphDepth d)
    (J : AuxiliaryField) (hJ : WallNullFamily (comparisonWalls J))
    (root : ℕ) (origin n : ℤ) : IsClosed (wallSublevel d J root origin n) := by
  by_cases hn : 0 ≤ origin + n
  · rw [wallSublevel_eq_nat hd J root origin n hn]
    exact fullWallBall_closed _ hJ _ _
  · rw [wallSublevel_empty_of_negative d J root origin n (lt_of_not_ge hn)]
    exact isClosed_empty

theorem local_wall_histories_empty_below (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (origins : ℕ → ℤ) (O : Set ℂ)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ O)).Finite) :
    ∃ lower : ℤ, ∀ s n, n < lower →
      (pt ⁻¹' wallSublevel d (J s) (roots s) (origins s) n) ∩ O = ∅ := by
  obtain ⟨reps, hreps⟩ := finite_range_representatives _ hf
  obtain ⟨upper, hu⟩ := (reps.finite_toSet.image origins).bddAbove
  refine ⟨-upper, ?_⟩
  intro s n hn
  obtain ⟨t, ht, he⟩ := hreps s
  rw [congrFun he n, wallSublevel_empty_of_negative]
  · simp
  · have := hu ⟨t, ht, rfl⟩
    omega

def relativeGraphOpen (d : DepthReader) (J : ExtensionArray)
    (roots : ℕ → ℕ) (origins : ℕ → ℤ) (s : ℕ) (n : ℤ) : Set ℂ :=
  (pt ⁻¹' wallSublevel d (J s) (roots s) (origins s) n)ᶜ

theorem relativeGraphOpen_mesh {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome)
    (z : ℂ) (r t : ℝ) (hrt : r < t) (s : ℕ) :
    ∃ N : ℤ, ∀ n ≥ N,
      ∀ x ∈ relativeGraphOpen d J roots origins s n ∩ closedBall z r,
        closure (connectedComponentIn (relativeGraphOpen d J roots origins s n) x) ⊆
          ball z t := by
  obtain ⟨N, hN⟩ := hm s (roots s) (hr s) z r t hrt
  refine ⟨(N : ℤ) - origins s, ?_⟩
  intro n hn x hx
  have hpos : 0 ≤ origins s + n := by omega
  have hnat : N ≤ (origins s + n).toNat := by omega
  simp only [relativeGraphOpen, wallSublevel_eq_nat hd _ _ _ _ hpos] at hx ⊢
  exact hN _ hnat x hx

theorem uniform_relativeGraphOpen_mesh {d : DepthReader} (hd : IsGraphDepth d)
    (J : ExtensionArray) (roots : ℕ → ℕ) (origins : ℕ → ℤ)
    (hJ : ∀ s, WallNullFamily (comparisonWalls (J s)))
    (hm : ∀ s, GraphLocalMesh d (J s))
    (hr : ∀ s, (comparisonWalls (J s) (roots s)).isSome)
    (z : ℂ) (r t : ℝ) (hrt : r < t)
    (hf : (range (fun s n => (pt ⁻¹' wallSublevel d (J s) (roots s)
      (origins s) n) ∩ ball z t)).Finite) :
    ∃ N : ℤ, ∀ s n, N ≤ n →
      ∀ x ∈ relativeGraphOpen d J roots origins s n ∩ closedBall z r,
        closure (connectedComponentIn (relativeGraphOpen d J roots origins s n) x) ⊆
          ball z t := by
  apply uniform_graph_internal_of_finite_histories _ (closedBall z r) (ball z t)
    (closedBall_subset_ball hrt)
  · intro s n
    exact (((wallSublevel_closed hd _ (hJ s) _ _ _).preimage
      OnePoint.continuous_coe).isOpen_compl).inter isOpen_ball
  · apply (hf.image (fun f : ℤ → Set ℂ => fun n => ball z t \ f n)).subset
    rintro _ ⟨s, rfl⟩
    refine ⟨_, ⟨s, rfl⟩, funext fun n => ?_⟩
    ext x
    simp only [relativeGraphOpen, mem_sdiff, mem_inter_iff, mem_compl_iff]
    tauto
  · exact relativeGraphOpen_mesh hd J roots origins hm hr z r t hrt

end CriticalFK.P221
