import CriticalFK.P932Kernels

/-! A reusable route from the universal branch reader to averaged kernels. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P932
open S07

theorem aemeasurable_section_map {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α × β → γ} (hf : AEMeasurable f (μ.prod ν)) :
    AEMeasurable (fun a => ν.map (fun b => f (a, b))) μ := by
  have hg := measurable_section_map ν hf.measurable_mk
  apply hg.aemeasurable.congr
  exact (Measure.ae_ae_of_ae_prod hf.ae_eq_mk).mono fun _ ha =>
    (Measure.map_congr ha).symm

theorem familyKernel_aemeasurable_of_reader (hr : P474.UniversalBranchReader)
    (c : ℝ) (m : ℕ) (μ : Measure ((Fin m → ℝ) × S05.D))
    (hμ : IsFiniteMeasure μ) : AEMeasurable (familyKernel c m) μ := by
  let := hμ
  have := P474.field_prob c
  have hf : AEMeasurable
      (fun w : ((Fin m → ℝ) × S05.D) × IGBlueprint.Fld IGBlueprint.dWin =>
        S44.familyPaths w.1.2 c w.2 w.1.1) (μ.prod (S44.levelLaw c)) := by
    apply aemeasurable_pi_iff.2
    intro i
    let r : ((Fin m → ℝ) × S05.D) × IGBlueprint.Fld IGBlueprint.dWin →
        P474.BranchSeed := fun w => (freshMarked w.1.2 (w.1.1 i), c, w.2)
    have hm : Measurable r :=
      (P474.measurable_fresh.comp
        (measurable_fst.snd.prodMk ((measurable_pi_apply i).comp measurable_fst.fst))).prodMk
          (measurable_const.prodMk measurable_snd)
    have hb := (hr ((μ.prod (S44.levelLaw c)).map r) inferInstance).comp_aemeasurable
      hm.aemeasurable
    exact measurable_branchPath.comp_aemeasurable hb
  exact aemeasurable_section_map μ (S44.levelLaw c) hf

end CriticalFK.P932
#print axioms CriticalFK.P932.familyKernel_aemeasurable_of_reader
