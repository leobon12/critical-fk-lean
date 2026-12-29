import CriticalFK.S13StatementsUnits
import CriticalFK.F08Operations
import Mathlib.Probability.Kernel.Composition.Lemmas

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace CriticalFK.P314

/-- Both the observed coordinates and the payload are transported. -/
lemma transport_compProd {S U S' U' : Type} [MeasurableSpace S]
    [MeasurableSpace U] [MeasurableSpace S'] [MeasurableSpace U']
    (ρ : Measure S) [SFinite ρ] (K : Kernel S U) [IsMarkovKernel K]
    (s : S ≃ᵐ S') (u : U ≃ᵐ U') :
    (ρ ⊗ₘ K).map (fun z => (s z.1, u z.2)) =
      (ρ.map s) ⊗ₘ (K.comap s.symm s.symm.measurable).map u := by
  have hm := F08.map_condition ρ K s s.measurable
    (K.comap s.symm s.symm.measurable) (by simp)
  rw [Measure.compProd_map u.measurable, ← hm,
    Measure.map_map (measurable_id.prodMap u.measurable)
      (show Measurable (fun z : S × U => (s z.1, z.2)) from
        (s.measurable.comp measurable_fst).prodMk measurable_snd)]
  rfl

/-- L7.21-kernels: known-density invariance followed by measurable transport. -/
theorem L7_21_kernels_of : CriticalFK.S13.L7_21_kernels := by
  intro S U S' U' _ _ _ _ ρ _ K _ s u w hw hw0 hwfin
  have : IsProbabilityMeasure (F08.tilt ρ w) := F08.tilt_probability ρ w hw0 hwfin
  have := Kernel.IsMarkovKernel.map (K.comap s.symm s.symm.measurable) u.measurable
  dsimp only
  rw [F08.tilt_compProd ρ K w hw hwfin, transport_compProd,
    Measure.fst_compProd]

end CriticalFK.P314
