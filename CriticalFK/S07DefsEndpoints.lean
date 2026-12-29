import CriticalFK.S07DefsCanonical

/-! Endpoint repair: the raw S05 inverse clock is total and has junk value
zero when its defining set is empty. The paper's closed trunk is its spatial
completion, not that raw value. Keep the original raw interface unchanged. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.S07

/-- Actual closed trunk, with the target assigned at and after corner lifetime. -/
def completedTrunk {D : Type} (b : Branch D) (t : ℝ≥0) : ℂ :=
  if (t : ℝ≥0∞) < b.exploration.lifetime then b.exploration.geometry.trunk t
  else b.parent.chart b.parent.target

def CompletedSimpleTrunk {D : Type} (b : Branch D) : Prop :=
  ContinuousOn (completedTrunk b) (Icc 0 b.exploration.lifetime.toNNReal) ∧
  Set.InjOn (completedTrunk b) (Icc 0 b.exploration.lifetime.toNNReal)

lemma completedTrunk_before {D : Type} (b : Branch D) (t : ℝ≥0)
    (h : (t : ℝ≥0∞) < b.exploration.lifetime) :
    completedTrunk b t = b.exploration.geometry.trunk t := by simp [completedTrunk, h]

lemma completedTrunk_after {D : Type} (b : Branch D) (t : ℝ≥0)
    (h : b.exploration.lifetime ≤ (t : ℝ≥0∞)) :
    completedTrunk b t = b.parent.chart b.parent.target := by
  simp [completedTrunk, not_lt.mpr h]

end CriticalFK.S07
