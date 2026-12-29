import CriticalFK.F04ReturnTime
import CriticalFK.F04StoppedDensityBound
import CriticalFK.F04RawTerminalProbability

/-! # A uniform bound for later excursions of the perimeter. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Localization

def pathPerimeter (z : ℝ × ℝ) (t : ℝ≥0) (w : CadlagPath) : ℝ :=
  (z + w.val t).1 + (z + w.val t).2

lemma perimeter_rightContinuous (z : ℝ × ℝ) :
    ∀ w : CadlagPath, IsRightContinuous (fun t => pathPerimeter z t w) := by
  intro w
  exact (w.2.continuous_comp
    (((continuous_const (y := z.1)).add continuous_fst).add
      ((continuous_const (y := z.2)).add continuous_snd))).isRightContinuous

lemma perimeter_adapted {P : Measure CadlagPath}
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P) (z : ℝ × ℝ) :
    ∀ t, Measurable[𝓕.rightCont t] (pathPerimeter z t) := by
  intro t
  have h := (h𝓕.adapted t).mono (𝓕.le_rightCont t) le_rfl
  exact (measurable_const.add h.fst).add (measurable_const.add h.snd)

theorem localLaw_return_bound {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace CadlagPath)}
    (h𝓕 : MoT.Lev.IsIncrFilt 𝓕 (fun t (w : CadlagPath) => w.val t) P)
    {a b : ℝ} (ha : 0 < a) {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc a b)
    (T : ℝ≥0) {σ : CadlagPath → ℝ≥0}
    (hσ : IsStoppingTime 𝓕.rightCont (fun w => (σ w : WithTop ℝ≥0)))
    (hle : ∀ w, σ w ≤ boxExit z a b T w)
    {A : Set CadlagPath} (hA : MeasurableSet[hσ.measurableSpace] A)
    {ε : ℝ} (hε : 0 < ε) :
    localLaw P z a b T
      (A ∩ {w | ∃ t, σ w ≤ t ∧ t < boxExit z a b T w ∧ ε < pathPerimeter z t w}) ≤
      ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) * P A := by
  let ρ := returnAbove (pathPerimeter z) σ ε T
  let τ := boxExit z a b T
  have hρ := returnAbove_stopping (perimeter_adapted h𝓕 z)
    (perimeter_rightContinuous z) hσ ε T
  have hτ := boxExit_stopping h𝓕 z a b T
  have hmin : IsStoppingTime 𝓕.rightCont (fun w => ((min (ρ w) (τ w) : ℝ≥0) : WithTop ℝ≥0)) :=
    hρ.min hτ
  have hσρ : ∀ w, σ w ≤ ρ w :=
    le_returnAbove hε.le (fun w => (hle w).trans (boxExit_le z a b T w))
  have hAm : MeasurableSet[hmin.measurableSpace] A :=
    (hσ.measurableSpace_mono hmin (fun w =>
      WithTop.coe_le_coe.mpr (le_min (hσρ w) (hle w)))) _ hA
  have hE : MeasurableSet[hmin.measurableSpace] (A ∩ {w | ρ w < τ w}) :=
    hAm.inter (measurableSet_lt_min_stop hρ hτ)
  have hm : Measurable (fun w => min (ρ w) (τ w)) :=
    (measurable_finite_stop hmin).mono hmin.measurableSpace_le le_rfl
  have he : {w | ∃ t, σ w ≤ t ∧ t < boxExit z a b T w ∧ ε < pathPerimeter z t w} =
      {w | ρ w < τ w} := by
    ext w
    exact (returnAbove_lt_iff hε.le (boxExit_le z a b T w)).symm
  rw [he]
  apply localLaw_at_stop_le hP h𝓕 ha hz T hm hmin (fun _ => min_le_right _ _) hE
    inter_subset_left
  intro w hw
  rw [min_eq_left hw.2.le]
  exact killedPower_two_le_of_sum hε
    (returnAbove_value (perimeter_rightContinuous z) hε
      (hw.2.trans_le (boxExit_le z a b T w)))

theorem levelLaw_raw_return_bound {P : Measure CadlagPath} (hP : IsCauchyPairLaw P)
    {z : ℝ × ℝ} {m n : ℕ} (hz : z ∈ coreBox m) (hmn : m ≤ n)
    (M : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    localLaw P z (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) ((n : ℝ≥0) + 1)
      (positiveExitEvent z m M ∩ {w | ∃ t, exitLevel z m w ≤ t ∧ t < exitLevel z n w ∧
        ε < pathPerimeter z t w}) ≤
      ENNReal.ofReal ((killedPower 2 z)⁻¹ * (ε ^ 2)⁻¹) * P (positiveExitEvent z m M) :=
  localLaw_return_bound hP (Markov.raw_increment_filtration hP) (by positivity)
    (coreBox_mono hmn hz) _ (boxExit_stopping (Markov.raw_increment_filtration hP) z _ _ _)
    (exitLevel_mono z hmn) (positiveExitEvent_at_stop hP z m M) hε

#print axioms localLaw_return_bound
#print axioms levelLaw_raw_return_bound

end CriticalFK.F04.Localization
