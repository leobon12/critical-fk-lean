import CriticalFK.P1414Reference
import CriticalFK.P1414Upper

/-! Uniform upper winding probabilities in the prescribed ordinary chart. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P1414
open I01

/-- P523 Gap1. The earlier surface companion supplies the common reference-metric law;
the actual cost marginals are already proved by P514. -/
theorem Gap1_of (hin : CriticalFK.I01.OrdinaryExtractionInput)
    (hcomp : CriticalFK.I01.OrdinarySurfaceCompanion) : CriticalFK.P523.Gap1 := by
  intro ξ D hD η hη _
  obtain ⟨q, ha, hb⟩ := P372.exists_radii
    (x := shellGeometry.inner * prototypeShell.radius)
    (y := shellGeometry.outer * prototypeShell.radius)
    (by norm_num [shellGeometry, prototypeShell])
    (by norm_num [shellGeometry, prototypeShell])
  obtain ⟨M, hM, hcut⟩ := uniform_reference hcomp hin ξ D hD q ha hb (half_pos hη)
  exact ⟨M, hM, upperCDF_of_reference hin ξ D hD q ha hb hη hM hcut⟩

end CriticalFK.P1414

#print axioms CriticalFK.P1414.Gap1_of
#print axioms CriticalFK.P523.Gap1
