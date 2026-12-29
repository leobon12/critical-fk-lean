import CriticalFK.F04StoppedPaths
import CriticalFK.F04RightContDynkin

/-! # The stopped path is measurable at its stopping time. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

lemma raw_progressive_rightCont {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P) :
    IsStronglyProgressive 𝓕.rightCont (fun t (w : CadlagPath) => w.val t) := by
  have hL : IsStronglyProgressive 𝓕.rightCont (fun t (w : CadlagPath) => (w.val t).1) := by
    apply InteractingSLE.isStronglyProgressive_of_rightContinuous
    · exact fun t => (((h𝓕.adapted t).mono (𝓕.le_rightCont t) le_rfl).fst).stronglyMeasurable
    · exact fun w t => continuousWithinAt_Ioi_iff_Ici.mp
        ((w.2.continuous_comp continuous_fst).isRightContinuous t)
  have hR : IsStronglyProgressive 𝓕.rightCont (fun t (w : CadlagPath) => (w.val t).2) := by
    apply InteractingSLE.isStronglyProgressive_of_rightContinuous
    · exact fun t => (((h𝓕.adapted t).mono (𝓕.le_rightCont t) le_rfl).snd).stronglyMeasurable
    · exact fun w t => continuousWithinAt_Ioi_iff_Ici.mp
        ((w.2.continuous_comp continuous_snd).isRightContinuous t)
  exact fun t => (hL t).prodMk (hR t)

lemma measurable_finite_stop {Ω : Type*} [m : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0}
    (hτ : IsStoppingTime 𝓕 (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] τ := by
  have h := hτ.measurable.untopA
  simpa only [WithTop.untopA, WithTop.untopD_coe] using h

theorem measurable_stoppedSample_stopping {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {τ : CadlagPath → ℝ≥0}
    (hτ : IsStoppingTime 𝓕.rightCont (fun w => (τ w : WithTop ℝ≥0))) :
    Measurable[hτ.measurableSpace] (stoppedSample τ) := by
  apply (measurable_finite_stop hτ).prodMk
  apply Measurable.subtype_mk
  refine @Measurable.of_eval CadlagPath ℝ≥0 (fun _ => ℝ × ℝ) hτ.measurableSpace _ _ ?_
  intro t
  have hmin := hτ.min_const t
  have hm := measurable_stoppedValue (raw_progressive_rightCont h𝓕) hmin
  have hm' := hm.mono (hmin.measurableSpace_mono hτ (fun w => min_le_left _ _)) le_rfl
  convert! hm' using 1
  funext w
  simp only [stopPath_apply, stoppedValue, ← WithTop.coe_min, WithTop.untopA,
    WithTop.untopD_coe, min_comm]

lemma boxExit_mono (z : ℝ × ℝ) {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b')
    {T T' : ℝ≥0} (hT : T ≤ T') (w : CadlagPath) :
    boxExit z a b T w ≤ boxExit z a' b' T' w := by
  have hs : Icc a b ×ˢ Icc a b ⊆ Icc a' b' ×ˢ Icc a' b' :=
    Set.prod_mono (Icc_subset_Icc ha hb) (Icc_subset_Icc ha hb)
  exact ((hittingBtwn_apply_anti (fun t (v : CadlagPath) => z + v.val t) 0 T w)
    (compl_subset_compl.mpr hs)).trans
      ((hittingBtwn_apply_mono_right (fun t (v : CadlagPath) => z + v.val t)
        (Icc a' b' ×ˢ Icc a' b')ᶜ 0 w) hT)

theorem measurable_restrictStopped {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    (z : ℝ × ℝ) (a b : ℝ) (T : ℝ≥0) : Measurable (restrictStopped z a b T) := by
  have hm : Measurable (fun v : StoppedPath => boxExit z a b T v.2) :=
    (measurable_boxExit (Markov.raw_increment_filtration hP) z a b T).comp measurable_snd
  exact (measurable_fst.min hm).prodMk
    (measurable_stopPath.comp ((measurable_fst.min hm).prodMk measurable_snd))

#print axioms measurable_stoppedSample_stopping
#print axioms boxExit_mono

end CriticalFK.F04.Localization
