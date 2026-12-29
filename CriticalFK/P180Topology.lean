import CriticalFK.S09StatementsAssembly
import CriticalFK.F06Selection
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! # P180: the diagonal selection and the topology of the target sphere -/

noncomputable section
open Set Filter Topology MeasureTheory
namespace CriticalFK.P180

theorem HomeomorphismSelection_of : CriticalFK.S09.HomeomorphismSelection := by
  intro X _ Y _ G hne happrox
  exact F06.select_near_homeomorphisms G hne happrox

/-- Stereographic projection, extended to the point at infinity. -/
theorem TargetSphereTopology_of : CriticalFK.S09.TargetSphereTopology :=
  ⟨onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp [Complex.finrank_real_complex])⟩

end CriticalFK.P180
