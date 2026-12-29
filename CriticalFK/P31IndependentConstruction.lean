import CriticalFK.P31Realization
import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

/-- Two independent copies of the entire jump-coupled family, with a common
completed Poisson filtration for every index on each side. -/
theorem independent_realizations (c : ℝ) (hc : 0 < c) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
      (N : Fin 2 → Ω → Measure JumpSpace) (Y : Bool → Index → Fin 2 → Ω → Path),
      IsProbabilityMeasure P ∧
      (∀ i, Measurable (N i)) ∧
      (∀ i, MoT.Lev.IsPoisson (N i) (intensity c 1 false) P) ∧
      iIndepFun (fun i ω => (N i ω, fun skew r => Y skew r i ω)) P ∧
      (∀ skew r i, ∀ᵐ ω ∂P,
        eval (Y skew r i ω) = signedLimit c r skew (transportAtoms r skew (N i ω))) ∧
      (∀ skew r i, Realization P c r skew (Y skew r i)
        (fun ω => transportAtoms r skew (N i ω)) (poissonFiltration (N i) P)) := by
  classical
  let P0 := MoT.POIA.poissonLaw (intensity c 1 false)
  have h0 : MoT.Lev.IsPoisson id (intensity c 1 false) P0 :=
    MoT.POIA.isPoisson_poissonLaw _
  haveI : IsProbabilityMeasure P0 := MoT.POIA.isProbabilityMeasure h0
  choose Z he hR using fun skew r => transported_realization hc r skew h0 measurable_id
  let Ω := Fin 2 → Measure JumpSpace
  let P : Measure Ω := Measure.infinitePi (fun _ : Fin 2 => P0)
  let N : Fin 2 → Ω → Measure JumpSpace := fun i ω => ω i
  let Y : Bool → Index → Fin 2 → Ω → Path := fun skew r i ω => Z skew r (ω i)
  have hmN (i : Fin 2) : Measurable (N i) := measurable_pi_apply i
  have hmY (skew : Bool) (r : Index) (i : Fin 2) : Measurable (Y skew r i) :=
    (hR skew r).measurable_path.comp (hmN i)
  have hN (i : Fin 2) : MoT.Lev.IsPoisson (N i) (intensity c 1 false) P := by
    apply MoT.POIA.isPoisson_of_identDistrib h0
    refine ⟨measurable_id.aemeasurable, (hmN i).aemeasurable, ?_⟩
    rw [Measure.map_id]
    exact (measurePreserving_eval_infinitePi (μ := fun _ : Fin 2 => P0) i).map_eq.symm
  have heY (skew : Bool) (r : Index) (i : Fin 2) : ∀ᵐ ω ∂P,
      eval (Y skew r i ω) = signedLimit c r skew (transportAtoms r skew (N i ω)) :=
    (measurePreserving_eval_infinitePi (μ := fun _ : Fin 2 => P0) i).quasiMeasurePreserving.ae
      (he skew r)
  refine ⟨Ω, inferInstance, P, N, Y, inferInstance, hmN, hN, ?_, heY, ?_⟩
  · exact iIndepFun_infinitePi (P := fun _ : Fin 2 => P0)
      (X := fun _ ν => (ν, fun skew r => Z skew r ν))
      (fun _ => measurable_id.prodMk (measurable_pi_iff.mpr fun skew =>
        measurable_pi_iff.mpr fun r => (hR skew r).measurable_path))
  · intro skew r i
    exact realization_of_stable hc r skew (hN i) (hmN i) (hmY skew r i) (heY skew r i)
      (path_stable hc r skew (transport_poisson hc.le r skew (hN i))
        ((measurable_transportAtoms r skew).comp (hmN i)) (hmY skew r i) (heY skew r i))

end CriticalFK.P31
