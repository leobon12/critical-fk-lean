import CriticalFK.S10StatementsWalls
import Mathlib.Probability.Independence.Basic

noncomputable section
open MeasureTheory ProbabilityTheory

namespace CriticalFK.P208

/-- Only the measurability conjunct of each `WallMapSpec` is needed. -/
theorem P6_1_independent_of (h : S10.U6_1h) : S10.P6_1_independent := by
  intro X _ P hP
  let : IsProbabilityMeasure P := hP
  exact indepFun_prod measurable_id
    (measurable_id.prodMk ((h false).1.1.prodMk (h true).1.1))

/-- Assembly preserves every conjunct, including the joint surface independence. -/
theorem P6_1_of (hb : S10.U6_1b) (hh : S10.U6_1h)
    (hl : S10.P6_1_local) (hg : S10.P6_1_geometry) : S10.P6_1 :=
  ⟨hb, hh, hl, hg, P6_1_independent_of hh⟩

end CriticalFK.P208
