import CriticalFK.P215Reverse
import CriticalFK.P215MeshReach
import CriticalFK.P210Final

/-! Breadth-first identification. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P215
open S10

/-- All radii, bipartiteness, and reachability of every eligible wall. -/
theorem L6_9_balls_of (h1 : CriticalFK.S10.U6_1a) (h2 : CriticalFK.S10.P6_1)
    (h3 : CriticalFK.S10.L6_8) : CriticalFK.S10.L6_9_balls := by
  have hcomp := P201.U6_2a_of h1
  have hlocal := P210.L6_5_of h1
  have hterm := wall_sweep_geometry_of h1 h2 (P211.D6_6_kernel_of h1 hcomp)
  filter_upwards [P211.ae_ctx h1 hcomp hlocal h2, P209.U6_2b_of h1 h2,
    hterm, wall_uniform_mesh_of h1 h2 h3, h2.2.2.2.1] with J C hpar ht hm hgeom W hW s hs
  obtain ⟨P, r, hP⟩ := (hpar W hW s).1
  obtain ⟨σ, hσ, hlev, hA⟩ := (hpar W hW s).2 P r hP
  obtain ⟨b, rfl⟩ : ∃ b, P211.sg b = σ := by
    rcases hσ with rfl | rfl
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  have hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V :=
    fun V hV => (hgeom.1 W V hW hV).1
  refine ⟨fun j => Subset.antisymm (sweep_drawn_subset C hW hs hP hA j)
    (sweep_ball_subset C hW hs hP hNC hA (ht W hW s hs).2 j), ?_, ?_⟩
  · exact fun L M ha => adjacent_kind_ne hW (C.val false).2.2.2 (C.val true).2.2.2 ha
  · exact sweep_reachable C hW hs (ht W hW s hs).2 (hm W hW s hs) hP hA

end CriticalFK.P215
