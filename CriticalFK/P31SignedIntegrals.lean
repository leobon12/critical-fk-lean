import CriticalFK.P31SignedMeasures
import CriticalFK.P31HalfLevy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma positiveAtoms_integral (ν : Measure JumpSpace) (I : Set ℝ≥0)
    (hI : MeasurableSet I) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ z in I ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂positiveAtoms ν) =
      ∫⁻ z in I ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂ν := by
  rw [positiveAtoms, Measure.restrict_restrict (hI.prod measurableSet_Ioi)]
  rw [inter_eq_left.mpr (prod_mono (subset_univ _) (Ioi_subset_Ioi hδ))]

lemma negativeAtoms_integral (ν : Measure JumpSpace) (I : Set ℝ≥0)
    (hI : MeasurableSet I) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ z in I ×ˢ Ioi δ, ENNReal.ofReal z.2 ∂negativeAtoms ν) =
      ∫⁻ z in I ×ˢ Iio (-δ), ENNReal.ofReal (-z.2) ∂ν := by
  have hmap : Measurable fun z : JumpSpace => (z.1, -z.2) := by fun_prop
  have he : (fun z : JumpSpace => (z.1, -z.2)) ⁻¹' (I ×ˢ Ioi δ) ∩
      univ ×ˢ Iio 0 = I ×ˢ Iio (-δ) := by
    ext z
    simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioi, mem_Iio, mem_univ, true_and]
    constructor
    · rintro ⟨⟨hz, h1⟩, h2⟩
      exact ⟨hz, by linarith⟩
    · rintro ⟨hz, h1⟩
      exact ⟨⟨hz, by linarith⟩, by linarith⟩
  rw [negativeAtoms, setLIntegral_map (hI.prod measurableSet_Ioi)
    measurable_snd.ennreal_ofReal hmap,
    Measure.restrict_restrict (hmap (hI.prod measurableSet_Ioi)), he]

lemma positiveAtoms_time_restrict (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) :
    positiveAtoms (ν.restrict (I ×ˢ univ)) = (positiveAtoms ν).restrict (I ×ˢ univ) := by
  unfold positiveAtoms
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi),
    Measure.restrict_restrict (hI.prod .univ), inter_comm]

lemma negativeAtoms_time_restrict (ν : Measure JumpSpace) {I : Set ℝ≥0}
    (hI : MeasurableSet I) :
    negativeAtoms (ν.restrict (I ×ˢ univ)) = (negativeAtoms ν).restrict (I ×ˢ univ) := by
  have hmap : Measurable fun z : JumpSpace => (z.1, -z.2) := by fun_prop
  unfold negativeAtoms
  rw [Measure.restrict_map hmap (hI.prod .univ)]
  have he : (fun z : JumpSpace => (z.1, -z.2)) ⁻¹' (I ×ˢ univ) = I ×ˢ univ := by
    ext z
    simp
  rw [he, Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Iio),
    Measure.restrict_restrict (hI.prod .univ), inter_comm]

lemma halfTruncation_restrict_window (μ : Measure ℝ) {ν : Measure JumpSpace}
    (hfin : ∀ (n : ℕ) (t : ℝ≥0),
      ∫⁻ z in Iic t ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2 ∂ν ≠ ⊤)
    (n : ℕ) {s t : ℝ≥0} (hst : s ≤ t) :
    halfTruncation μ ν n t - halfTruncation μ ν n s =
      (∫⁻ z in univ ×ˢ Ioi (cutoff n), ENNReal.ofReal z.2
        ∂ν.restrict (Ioc s t ×ˢ univ)).toReal -
        ((t - s : ℝ≥0) : ℝ) * ∑ k ∈ Finset.range n, bandMean μ (shell k) := by
  rw [Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi),
    prod_inter_prod, univ_inter, inter_univ]
  exact halfTruncation_window μ hfin n hst

end CriticalFK.P31
