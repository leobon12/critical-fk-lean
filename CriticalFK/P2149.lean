import CriticalFK.P2149Tile
import CriticalFK.P1548Plan
import CriticalFK.P2135Cuts

/-! P2149: **`P1548.Gap15`** (completion, parts only). Almost every input has the few facts which are used (`Grown`); the rest is deterministic (`tiling`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2149
open I01

/-- Every good sample has these facts. -/
theorem grown_of {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} (S : P1860.Fit x ω) : Grown (surfaceInput x ω) := by
  refine ⟨P2135.tree_fine S, fun a i => ?_⟩
  have F := P2066.facts_of S
  obtain ⟨τ, h1, h2⟩ := F.tree.kid a i
  obtain ⟨k, h⟩ := F.born_of h1 h2
  exact ⟨k, τ, h⟩

/-- **The task.** All hypotheses are named statements. -/
theorem Gap15_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.U6_1b) : CriticalFK.P1548.Gap15 := by
  intro Ω _ _ y hy q hq
  refine ⟨{r | Grown r.1.1}, ?_, fun r hr π F => tiling hr F⟩
  have hA : ∀ᵐ ω ∂y.primary.law, ω ∈ {ω | Grown (surfaceInput y ω)} := (P1860.fit_ae h1 h3 hy).mono fun ω h => grown_of h.1
  filter_upwards [P1548.sample_of hC h6 hy hq hA] with r ⟨ω, h, e⟩
  show Grown r.1.1
  rw [← e]; exact h

end CriticalFK.P2149
#print axioms CriticalFK.P2149.Gap15_of
#check (CriticalFK.P2149.Gap15_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.S02.CLE4SphereLaw → CriticalFK.S10.U6_1b → CriticalFK.P1548.Gap15)
