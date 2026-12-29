import CriticalFK.P1331Retained
import CriticalFK.P1331Compact
import CriticalFK.P1298Rows

noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1331
open I01

/-- A compatible metric, retaining the declared local Skorokhod topology. -/
@[instance_reducible] def pathMetric : MetricSpace S12.SidePath := by
  have : TopologicalSpace.MetrizableSpace S12.SidePath :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  exact TopologicalSpace.metrizableSpaceMetric _

attribute [local instance] pathMetric

def zeroPath : S12.SidePath := stepWordPath 0 []

def sweepPath (c : FiniteChartCode) (P : ℝ) (i : ℕ) (k : RawChartKey c) :
    S12.SidePath := stepWordPath P (keyWord c k i)

def sweepTime (c : FiniteChartCode) (P : ℝ) (i : ℕ) (k : RawChartKey c) : ℝ :=
  ((keyWord c k i).length : ℝ) / F05.peelingTime P

/-- Only duration and the two scaled endpoint coordinates, not any payload. -/
def sweepSize (c : FiniteChartCode) (P : ℝ) (i : ℕ) (k : RawChartKey c) : ℝ :=
  max (sweepTime c P i k)
    (max |((wordEndpoint (keyWord c k i)).1 : ℝ) / P|
      |((wordEndpoint (keyWord c k i)).2 : ℝ) / P|)

def sweepDistance (c : FiniteChartCode) (P : ℝ) (i : ℕ) (k : RawChartKey c) : ℝ :=
  dist (sweepPath c P i k) zeroPath

theorem keyWord_free (c : FiniteChartCode) (k : RawChartKey c) (i : ℕ)
    (hi : ¬ c.sweepRetained i) :
    keyWord c k i = if h : i < c.key.schema.sweeps then k.2.2.2 ⟨i,h⟩ else [] := by
  unfold keyWord
  split
  next w hw =>
    obtain ⟨l, b, r, _, hb, _⟩ := List.findSome?_eq_some_iff.mp hw
    split at hb
    next h => exact (hi ⟨b, List.idxOf_lt_length_iff.mp h⟩).elim
    next h => simp at hb
  next hw => rfl

theorem empty_path (P : ℝ) : stepWordPath P [] = zeroPath := by
  unfold zeroPath stepWordPath
  exact P1298.stepPath_const _ _ _ _ 0 (fun k => by ext i; fin_cases i <;> simp)
    (fun k => by ext i; fin_cases i <;> simp)

theorem outside_tight (hB : BlockReadoutBorel) :
    OnBlockCharts fun p F _ c => ∀ i, c.key.schema.sweeps ≤ i →
      IsTightMeasureSet (range fun j => coordinateLaw c (p.scale j) (F j c) i) := by
  intro Ω _ p F L hex c hc i hi
  have hn : ¬ c.sweepRetained i := by
    rintro ⟨b, hb⟩
    exact (not_lt_of_ge hi) (P1298.sweep_lt c hc b i hb)
  have he (j : ℕ) : coordinateLaw c (p.scale j) (F j c) i = Measure.dirac zeroPath := by
    rw [coordinateLaw_eq_raw hB c _ _ (hex.2.1.1 j c)]
    have hp := P1297.completedReference_probability c (p.scale j)
    have hf : (fun k : RawChartKey c => stepWordPath (p.scale j) (keyWord c k i)) =
        fun _ => zeroPath := by
      funext k
      rw [keyWord_free c k i hn, dite_eq_right (not_lt_of_ge hi), empty_path]
    rw [hf, Measure.map_const, measure_univ, one_smul]
  exact (path_tight (Measure.dirac zeroPath)).subset (by
    rintro _ ⟨j, rfl⟩
    exact he j)

theorem coordinate_singleton (hB : BlockReadoutBorel)
    (c : FiniteChartCode) (P : ℝ) (r : (b : Fin c.blocks) → LocalReading c b)
    (hr : ∀ b, Measurable (r b)) (i : ℕ) :
    IsTightMeasureSet {coordinateLaw c P r i} := by
  have := P1297.pathRecordLaw_probability hB c P r hr
  have : IsProbabilityMeasure (coordinateLaw c P r i) := by
    unfold coordinateLaw
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_pi_apply i).aemeasurable).2 inferInstance
  exact path_tight _

end CriticalFK.P1331
