import CriticalFK.F04PathDefinitions
import MoT.Pf.S27_F1e

/-! # Uniqueness of the raw Cauchy law on the càdlàg path space. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04

theorem raw_cauchy_unique {P Q : Measure CadlagPath}
    (hP : IsCauchyPairLaw P) (hQ : IsCauchyPairLaw Q) : P = Q := by
  letI := hP.1
  letI := hQ.1
  let L : CadlagPath → ℝ≥0 → ℝ := fun w t => (w.val t).1
  let R : CadlagPath → ℝ≥0 → ℝ := fun w t => (w.val t).2
  have hmL : Measurable L := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : Measurable R := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have hl : P.map L = Q.map L := by
    apply (MoT.Pf.S27_F1.identDistrib_of_isLevy hP.2.1 hQ.2.1 _).map_eq
    intro t
    exact ⟨(hP.2.2.2.2.1 t).aemeasurable, (hQ.2.2.2.2.1 t).aemeasurable,
      (hP.2.2.2.2.1 t).map_eq.trans (hQ.2.2.2.2.1 t).map_eq.symm⟩
  have hr : P.map R = Q.map R := by
    apply (MoT.Pf.S27_F1.identDistrib_of_isLevy hP.2.2.1 hQ.2.2.1 _).map_eq
    intro t
    exact ⟨(hP.2.2.2.2.2 t).aemeasurable, (hQ.2.2.2.2.2 t).aemeasurable,
      (hP.2.2.2.2.2 t).map_eq.trans (hQ.2.2.2.2.2 t).map_eq.symm⟩
  have hp : P.map (fun w => (L w, R w)) = Q.map (fun w => (L w, R w)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable).mp hP.2.2.2.1,
      (indepFun_iff_map_prod_eq_prod_map_map hmL.aemeasurable hmR.aemeasurable).mp hQ.2.2.2.1,
      hl, hr]
  let merge : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) → CoordinatePath := fun p t => (p.1 t, p.2 t)
  have hm : Measurable merge := Measurable.of_eval fun t =>
    ((measurable_pi_apply t).comp measurable_fst).prodMk
      ((measurable_pi_apply t).comp measurable_snd)
  have hc : P.map (fun w : CadlagPath => w.val) = Q.map (fun w : CadlagPath => w.val) := by
    have h := congrArg (Measure.map merge) hp
    rw [Measure.map_map hm (hmL.prodMk hmR), Measure.map_map hm (hmL.prodMk hmR)] at h
    exact h
  apply Measure.ext
  intro A hA
  change MeasurableSet[MeasurableSpace.comap (fun w : CadlagPath => w.val) inferInstance] A at hA
  obtain ⟨B, hB, rfl⟩ := hA
  rw [← Measure.map_apply measurable_subtype_coe hB,
    ← Measure.map_apply measurable_subtype_coe hB, hc]

#print axioms raw_cauchy_unique

end CriticalFK.F04
