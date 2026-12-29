import CriticalFK.P215SweepTransfer
import CriticalFK.P215SweepHoles
import CriticalFK.P215MeshTransfer
import CriticalFK.P215LocalGeometry
import CriticalFK.P211Walls
import CriticalFK.P201Main
import CriticalFK.P215Balls

/-! The approximation conclusion, with the wall-transfer dependencies explicit. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
namespace CriticalFK.P215
open S10

theorem L6_9_approximation_of_geometry (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S10.L6_9_balls)
    (h4 : CriticalFK.S10.L6_8) : CriticalFK.S10.L6_9_approximation := by
  have hk := P211.D6_6_kernel_of h1 (P201.U6_2a_of h1)
  filter_upwards [wall_sweep_geometry_of h1 h2 hk, wall_uniform_mesh_of h1 h2 h4,
    P211.ae_carpet h2.1 h2.2.1 false, h3, L6_9_local_of h2]
      with J hg hm hc he hl W hW s hs
  exact orderedApproximation_of_sweep hs (hg W hW s hs).1 (hg W hW s hs).2
    (hc W hW s) (he W hW s hs).1 (hl W hW s hs) (hm W hW s hs)

/-- The same conclusion with the ball identification discharged. -/
theorem L6_9_approximation_of (h1 : CriticalFK.S10.U6_1a)
    (h2 : CriticalFK.S10.P6_1) (h3 : CriticalFK.S10.L6_8) :
    CriticalFK.S10.L6_9_approximation :=
  L6_9_approximation_of_geometry h1 h2 (L6_9_balls_of h1 h2 h3) h3

end CriticalFK.P215
