import CriticalFK.F08Product

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.F08

/-- Replacing the revealed block data by an almost surely reconstructible tree/chart
encoding preserves its conditional kernel. Both encodings are measurable. -/
theorem reconstructible_condition {X U Y : Type} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace Y]
    (P : Measure (X × U)) [IsFiniteMeasure P]
    (κ : Kernel X U) [IsMarkovKernel κ] (hP : P = P.fst ⊗ₘ κ)
    (a : X → Y) (ha : Measurable a) (b : Y → X) (hb : Measurable b)
    (hba : ∀ᵐ x ∂P.fst, b (a x) = x) :
    let Q := P.map (fun z => (a z.1, z.2))
    Q = Q.fst ⊗ₘ κ.comap b hb := by
  have hq : P.map (fun z => (a z.1, z.2)) =
      (P.fst.map a) ⊗ₘ κ.comap b hb := by
    conv_lhs => rw [hP]
    apply map_condition P.fst κ a ha (κ.comap b hb)
    filter_upwards [hba] with x hx
    exact (congrArg κ hx).symm
  dsimp only
  rw [hq, Measure.fst_compProd]

/-- Further densities measurable from the revealed data (including actual projections
and volumes) preserve the same conditional kernels. -/
theorem observed_tilt {X U : Type} [MeasurableSpace X] [MeasurableSpace U]
    (P : Measure (X × U)) [IsProbabilityMeasure P]
    (κ : Kernel X U) [IsMarkovKernel κ] (hP : P = P.fst ⊗ₘ κ)
    (w : X → ℝ≥0∞) (hw : Measurable w)
    (hw0 : (∫⁻ x, w x ∂P.fst) ≠ 0) (hwfin : (∫⁻ x, w x ∂P.fst) ≠ ∞) :
    let Q := tilt P (fun z => w z.1)
    Q = Q.fst ⊗ₘ κ := by
  have hq : tilt P (fun z => w z.1) = (tilt P.fst w) ⊗ₘ κ := by
    conv_lhs => rw [hP]
    exact tilt_compProd P.fst κ w hw hwfin
  letI := tilt_probability P.fst w hw0 hwfin
  dsimp only
  rw [hq, Measure.fst_compProd]

/-- The exterior extension in Lemma 7.13 is a probability experiment. -/
theorem extend_probability {X U Z : Type} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Z] (P : Measure (X × U)) [IsProbabilityMeasure P]
    (q : Kernel X Z) [IsMarkovKernel q] : IsProbabilityMeasure (extend P q) := by
  unfold extend
  apply (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd).aemeasurable).2
  infer_instance

/-- Revealing a measurable actual projection preserves probability mass. -/
theorem reveal_probability {X U Y : Type} [MeasurableSpace X] [MeasurableSpace U]
    [MeasurableSpace Y] (P : Measure (X × U)) [IsProbabilityMeasure P]
    (f : X × U → Y) (hf : Measurable f) : IsProbabilityMeasure (reveal P f) := by
  unfold reveal
  exact (Measure.isProbabilityMeasure_map_iff
    ((measurable_fst.prodMk hf).prodMk measurable_snd).aemeasurable).2 inferInstance

end CriticalFK.F08
