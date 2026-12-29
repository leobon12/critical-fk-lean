import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P206

/-- A measurable observation of a sigma-finite measure need not have a
sigma-finite marginal. This tests the finite-window interface, not CLE. -/
theorem sigmaFinite_source_not_observation :
    SigmaFinite (Measure.count : Measure ℕ) ∧
      ¬ SigmaFinite ((Measure.count : Measure ℕ).map (fun _ => ())) := by
  refine ⟨inferInstance, ?_⟩
  intro h
  let := h
  have hlt := measure_singleton_lt_top
    (μ := (Measure.count : Measure ℕ).map (fun _ => ())) (a := ())
  have hinf : ((Measure.count : Measure ℕ).map (fun _ => ())) {()} = ∞ := by
    rw [Measure.map_apply measurable_const (measurableSet_singleton ())]
    simpa using (Measure.count_apply_infinite (Set.infinite_univ : (univ : Set ℕ).Infinite))
  rw [hinf] at hlt
  exact (lt_irrefl _) hlt

/-- In the example, every permitted finite observation window is empty. -/
theorem finite_constant_observation_window (E : Set Unit)
    (hE : (Measure.count : Measure ℕ) ((fun _ => ()) ⁻¹' E) < ∞) :
    (fun _ : ℕ => ()) ⁻¹' E = ∅ := by
  by_cases h : () ∈ E
  · have he : (fun _ : ℕ => ()) ⁻¹' E = univ := by ext; simp [h]
    rw [he, Measure.count_apply_infinite Set.infinite_univ] at hE
    exact False.elim ((lt_irrefl _) hE)
  · ext; simp [h]

/-- Consequently finite-window characteristic identities can hold for any
two proposed integrands when only the full-sample measure is sigma-finite. -/
theorem vacuous_finite_window_identity (f g : ℕ → ℂ) (E : Set Unit)
    (hE : (Measure.count : Measure ℕ) ((fun _ => ()) ⁻¹' E) < ∞) :
    (∫ n in (fun _ : ℕ => ()) ⁻¹' E, f n ∂Measure.count) =
      ∫ n in (fun _ : ℕ => ()) ⁻¹' E, g n ∂Measure.count := by
  rw [finite_constant_observation_window E hE]
  simp

/-- Sigma-finiteness of the observation marginal supplies precisely the
finite measurable record windows used in a conditional prescription. -/
theorem observation_windows {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure X) (R : X → Y) (hR : AEMeasurable R M)
    [SigmaFinite (M.map R)] :
    ∃ E : ℕ → Set Y, (∀ n, MeasurableSet (E n)) ∧
      (∀ n, M (R ⁻¹' E n) < ∞) ∧ (⋃ n, E n) = univ := by
  refine ⟨spanningSets (M.map R), measurableSet_spanningSets _, ?_, iUnion_spanningSets _⟩
  intro n
  rw [← Measure.map_apply_of_aemeasurable hR (measurableSet_spanningSets _ _)]
  exact measure_spanningSets_lt_top _ _

end CriticalFK.P206
