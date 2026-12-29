import CriticalFK.P1297Plan
import CriticalFK.P574Tight
import InteractingSLE.Foundations.Measure.Tightness

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology

namespace CriticalFK.P1331
open I01

def coordinateLaw (c : FiniteChartCode) (P : ℝ)
    (r : (b : Fin c.blocks) → LocalReading c b) (i : ℕ) : Measure S12.SidePath :=
  (P1297.pathRecordLaw c P r).map (fun w => w i)

/-- Compact containment is needed coordinate by coordinate; the product
assembly does not require independence or a complete metric on the path space. -/
theorem Gap2_outline
    (h : OnBlockCharts fun p F _ c => ∀ i,
      IsTightMeasureSet (range fun j => coordinateLaw c (p.scale j) (F j c) i)) :
    P1297.Gap2 := by
  intro Ω _ p F L hex c hc
  apply InteractingSLE.Prokhorov.isTightMeasureSet_pi
  intro i
  exact (h Ω p F L hex c hc i).subset (by
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact mem_range_self j)

/-- Finite measures on the declared path topology are tight. Standard Borel
regularity suffices; no replacement of the topology by a Polish one is made. -/
theorem path_tight (μ : Measure S12.SidePath) [IsFiniteMeasure μ] :
    IsTightMeasureSet {μ} := by
  letI : TopologicalSpace.MetrizableSpace S12.SidePath :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  exact P574.tight_singleton μ

end CriticalFK.P1331
