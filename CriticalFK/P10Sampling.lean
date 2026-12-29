import CriticalFK.ST2Sobolev
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
namespace CriticalFK.P10
open ST2

theorem sphere_secondCountable : SecondCountableTopology Sphere := by
  have hfin : Module.finrank ℝ ℂ + 1 = Fintype.card (Fin 3) := by
    simp [Complex.finrank_real_complex]
  let e : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq hfin
  exact e.isEmbedding.secondCountableTopology

end CriticalFK.P10
