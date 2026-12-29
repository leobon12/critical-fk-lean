import CriticalFK.P31SignedIntegrals

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

def halfWindow (μ : Measure ℝ) (u : ℝ≥0) (ν : Measure JumpSpace) : ℝ :=
  limUnder atTop fun n =>
    (∫⁻ z in univ ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν).toReal -
      (u : ℝ) * ∑ k ∈ Finset.range n, bandMean μ (shell k)

lemma measurable_halfWindow (μ : Measure ℝ) (u : ℝ≥0) : Measurable (halfWindow μ u) :=
  (StronglyMeasurable.limUnder fun n =>
    (((MoT.Pf.S27_F1.measurable_setLInt (.prod .univ measurableSet_Ioi)).ennreal_toReal).sub_const _).stronglyMeasurable).measurable

lemma halfWindow_eq (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (hu : ∀ T, TendstoUniformlyOn (fun n => halfTruncation μ ν n)
      (halfLimit μ ν) atTop (Iic T)) {s t : ℝ≥0} (hst : s ≤ t) :
    halfWindow μ (t - s) (ν.restrict (Ioc s t ×ˢ univ)) =
      halfLimit μ ν t - halfLimit μ ν s := by
  have ha := (hu t).tendsto_at (mem_Iic.mpr le_rfl)
  have hb := (hu s).tendsto_at (mem_Iic.mpr le_rfl)
  exact ((ha.sub hb).congr fun n => halfTruncation_restrict_window μ hfin n hst).limUnder_eq

lemma halfLimit_shift_eq (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (hu : ∀ T, TendstoUniformlyOn (fun n => halfTruncation μ ν n)
      (halfLimit μ ν) atTop (Iic T)) {s t : ℝ≥0} (hst : s ≤ t) :
    halfLimit μ (MoT.Pf.S27_F1.shiftM s ν) (t - s) =
      halfLimit μ ν t - halfLimit μ ν s := by
  have ha := (hu t).tendsto_at (mem_Iic.mpr le_rfl)
  have hb := (hu s).tendsto_at (mem_Iic.mpr le_rfl)
  refine ((ha.sub hb).congr fun n => ?_).limUnder_eq
  rw [halfTruncation_window μ hfin n hst]
  unfold halfTruncation
  have hs := MoT.Pf.S27_F1.setLInt_shiftM s (t - s) n ν
  change (∫⁻ z in Iic (t - s) ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2
    ∂MoT.Pf.S27_F1.shiftM s ν) = _ at hs
  rw [hs, add_tsub_cancel_of_le hst]
  rfl

lemma positiveAtoms_shift (ν : Measure JumpSpace) (s : ℝ≥0) :
    positiveAtoms (MoT.Pf.S27_F1.shiftM s ν) =
      MoT.Pf.S27_F1.shiftM s (positiveAtoms ν) := by
  have he : (fun z : JumpSpace => (z.1 - s, z.2)) ⁻¹' (univ ×ˢ Ioi 0) =
      univ ×ˢ Ioi 0 := by ext z; simp
  unfold positiveAtoms MoT.Pf.S27_F1.shiftM
  rw [Measure.restrict_map (MoT.Pf.S27_F1.measurable_shift_point s)
    (MeasurableSet.univ.prod measurableSet_Ioi), he,
    Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi),
    Measure.restrict_restrict (measurableSet_Ioi.prod .univ), inter_comm]

lemma negativeAtoms_shift (ν : Measure JumpSpace) (s : ℝ≥0) :
    negativeAtoms (MoT.Pf.S27_F1.shiftM s ν) =
      MoT.Pf.S27_F1.shiftM s (negativeAtoms ν) := by
  have hr : Measurable fun z : JumpSpace => (z.1, -z.2) := by fun_prop
  have ht := MoT.Pf.S27_F1.measurable_shift_point s
  have he : (fun z : JumpSpace => (z.1 - s, z.2)) ⁻¹' (univ ×ˢ Iio 0) =
      univ ×ˢ Iio 0 := by ext z; simp
  have he' : (fun z : JumpSpace => (z.1, -z.2)) ⁻¹' (Ioi s ×ˢ univ) =
      Ioi s ×ˢ univ := by ext z; simp
  unfold negativeAtoms MoT.Pf.S27_F1.shiftM
  rw [Measure.restrict_map ht (MeasurableSet.univ.prod measurableSet_Iio), he,
    Measure.restrict_map hr (measurableSet_Ioi.prod .univ), he',
    Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Iio),
    Measure.restrict_restrict (measurableSet_Ioi.prod .univ), inter_comm,
    Measure.map_map hr ht, Measure.map_map ht hr]
  rfl

end CriticalFK.P31
