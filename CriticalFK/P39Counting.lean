import CriticalFK.P39Trace
import CriticalFK.P140Loops
import Mathlib.MeasureTheory.Measure.GiryMonad

noncomputable section
open Set Topology MeasureTheory
open scoped ENNReal
namespace CriticalFK.P39
open ST3

theorem enumeration_exists : ∃ e : S07.LoopEnumerator, S07.IsLoopEnumerator e :=
  ⟨P140.enumerator, P140.enumerator_spec⟩

theorem loopSum_measurable (f : Loop → ℝ≥0∞) (hf : Measurable f) :
    Measurable fun Γ : LoopCollection => ST3.loopSum Γ f :=
  ST3.loopSum_measurable f hf

theorem countingMeasure_apply (Γ : LoopCollection) {s : Set Loop}
    (hs : MeasurableSet s) :
    countingMeasure Γ s = ST3.loopSum Γ (s.indicator (fun _ => 1)) := by
  classical
  simp only [countingMeasure, Measure.sum_apply _ hs, Measure.dirac_apply' _ hs,
    ST3.loopSum]
  rfl

theorem countingMeasure_measurable : Measurable countingMeasure := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp_rw [countingMeasure_apply _ hs]
  exact loopSum_measurable _ (measurable_const.indicator hs)

theorem countingMeasure_lintegral (Γ : LoopCollection) (f : Loop → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ a, f a ∂countingMeasure Γ = ST3.loopSum Γ f := by
  have : Countable (Occurrence Γ) := occurrence_countable Γ
  simp only [countingMeasure, lintegral_sum_measure, lintegral_dirac' _ hf, ST3.loopSum]

theorem finite_large_loops (Γ : LoopCollection) {ε : ℝ} (hε : 0 < ε) :
    {i : Occurrence Γ | ε ≤ (occurrenceLoop i).diameter}.Finite :=
  (finite_large_occurrences Γ (ε / 2) (by positivity)).subset
    (fun _ hi => lt_of_lt_of_le (half_lt_self hε) hi)

theorem large_count_measurable (ε : ℝ) :
    Measurable fun Γ : LoopCollection =>
      countingMeasure Γ {a | ε ≤ a.diameter} :=
  (Measure.measurable_coe (measurableSet_le measurable_const diameter_measurable)).comp
    countingMeasure_measurable

end CriticalFK.P39
