import CriticalFK.S10StatementsField
import IGBlueprint.Lib.N21_2FinModA
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N4_6FieldCompose

/-! D6.1a: the auxiliary field modulo one common period. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P200.Aux
open CriticalFK.S10 IGBlueprint.Lib

instance topFact : Fact (points (⊤ : Window)).Nonempty := ⟨⟨0, trivial⟩⟩

theorem uniformization_maps {U V : Window} {f : ℂ → ℂ}
    (h : IsUniformization (atInfinity f) (onSphere V) (onSphere U)) :
    (points U).Nonempty ∧ DifferentiableOn ℂ f (points V) ∧ InjOn f (points V) ∧
      MapsTo f (points V) (points U) := by
  obtain ⟨-, hU, hb, -, hd⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨x, z, hz, -⟩ := hU.2.nonempty
    exact ⟨z, hz⟩
  · intro z hz
    exact (hd z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  · intro x hx y hy hxy
    have := hb.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (congrArg pt hxy)
    exact OnePoint.coe_injective this
  · intro z hz
    obtain ⟨w, hw, he⟩ := hb.mapsTo ⟨z, hz, rfl⟩
    have : w = f z := OnePoint.coe_injective he
    exact this ▸ hw

theorem measurable_part (U : Window) : Measurable (localField U) :=
  (N21_2Fin.measurable_reduce _).comp ((N25_2.measurable_restrictField le_top).comp
    (N21_2Fin.measurable_rep commonPeriod_pos))

instance fieldStd (U : Window) : StandardBorelSpace (Fld U) :=
  LQGMetric.standardBorelSpace_distOn U

/-- A regular conditional law of the whole class given its restriction. -/
theorem exists_exteriorKernel (U : Window) : ∃ K, IsExteriorKernel U K := by
  have hrep : Measurable fun J : AuxiliaryField => J.rep :=
    N21_2Fin.measurable_rep commonPeriod_pos
  have hred : Measurable (reduceField (U := ⊤) commonPeriod) := N21_2Fin.measurable_reduce _
  refine ⟨(condDistrib (fun J : AuxiliaryField => J.rep) (localField U) auxiliaryLaw).map
    (reduceField commonPeriod), Kernel.IsMarkovKernel.map _ hred, ?_⟩
  rw [Measure.compProd_map hred,
    compProd_map_condDistrib (measurable_part U).aemeasurable,
    Measure.map_map (measurable_id.prodMap hred) ((measurable_part U).prodMk hrep)]
  congr 1
  funext J
  exact Prod.ext rfl (N21_2Fin.reduce_rep commonPeriod_pos J).symm
  exact hrep.aemeasurable

end Aux

open Aux CriticalFK.S10 IGBlueprint.Lib

/-- D6.1a, with no hypothesis. -/
theorem D6_1a_of : CriticalFK.S10.D6_1a := by
  refine ⟨rfl, rfl, auxiliaryLaw_spec, ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl, ?_⟩
  · intro P hP hG
    exact phaseMixture_eq P hG
  · intro U h k
    exact N21_2Fin.reduce_eq_iff
  · intro U V f hf
    obtain ⟨hU, hd, hi, hm⟩ := uniformization_maps hf
    have : Fact (points U).Nonempty := ⟨hU⟩
    refine ⟨(N21_2Fin.measurable_reduce _).comp
      ((N25_6.measurable_pullAdd_window hd hi hm continuousOn_const).comp
        (N21_2Fin.measurable_rep commonPeriod_pos)), ?_⟩
    intro h φ
    obtain ⟨P, hs, he, -, hj⟩ := N4_6FieldCompose.pullAdd_rule hd hi hm
      (continuousOn_const (c := (0 : ℝ)))
    exact ⟨P φ, hs φ, hj φ, he h φ⟩
  · have hg : MeasurableEmbedding (embeddingReal PlaneField) := measurableEmbedding_embeddingReal _
    refine ⟨fun J _ => embeddingReal PlaneField J.rep,
      fun x => reduceField commonPeriod
        (Function.extend (embeddingReal PlaneField) id (fun _ => 0) (x 0)), ?_, ?_, ?_⟩
    · exact measurable_pi_iff.mpr fun _ =>
        hg.measurable.comp (N21_2Fin.measurable_rep commonPeriod_pos)
    · exact (N21_2Fin.measurable_reduce _).comp
        ((hg.measurable_extend measurable_id measurable_const).comp (measurable_pi_apply 0))
    · refine Eventually.of_forall fun J => ?_
      show reduceField commonPeriod (Function.extend (embeddingReal PlaneField) id (fun _ => 0)
        (embeddingReal PlaneField J.rep)) = J
      rw [hg.injective.extend_apply]
      exact N21_2Fin.reduce_rep commonPeriod_pos J
  · intro U
    exact ⟨measurable_part U, Classical.epsilon_spec (exists_exteriorKernel U)⟩
  · rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (Real.pi / 8) = (Real.pi / 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    rfl

end CriticalFK.P200
