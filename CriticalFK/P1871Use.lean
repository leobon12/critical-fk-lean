import CriticalFK.P1871Defs
import CriticalFK.P705Joint
import CriticalFK.P705Target
import CriticalFK.P513Ordinary

/-! P1871: what `P567.Gap3` takes from the repaired formula: the law of the two fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1871
open I01 P701 P1758

/-- **The law of the fields**: draw sphere, loops, central loop, colour and height with `palmMeasure`, then the auxiliary field given
sphere and loops, and colour it (`P705.targetKernel`, `P705.paintTarget`). -/
theorem fieldLaw_eq [IsMarkovKernel fieldCompanionKernel] {Ω : Type} [MeasurableSpace Ω] {x : OrdinaryData Ω}
    (hx : IsOrdinaryExtraction x) {ℓ : ST2.State × ST3.Loop → ℝ} {b p c κ : ℝ}
    (h : x.law.map (fun ω => markedTarget (x.limit ω) (x.height ω)) = palmMeasure ℓ b p c κ) :
    P567.fieldLaw x = (palmMeasure ℓ b p c κ ⊗ₘ P705.targetKernel).map P705.targetFields := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have mx : Measurable fun ω => markedTarget (x.limit ω) (x.height ω) :=
    P705.markedTarget_measurable.comp (hx.2.2.2.1.prodMk hx.2.2.2.2.1)
  rw [← h, ← P705.push_compProd (κ := P705.targetKernel) mx,
    Measure.map_map P705.targetFields_measurable (mx.prodMap measurable_id), P567.fieldLaw, P705.ordinary_target_law hx]
  rfl

/-- `P567.Gap3` with the repaired hypothesis. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : OrdinaryData Ω), IsOrdinaryExtraction x → PalmFormula x →
    P567.FieldStable x

end CriticalFK.P1871
#print axioms CriticalFK.P1871.fieldLaw_eq
