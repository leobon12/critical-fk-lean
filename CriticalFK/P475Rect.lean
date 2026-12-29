import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! P475: **from rectangles to all events of a pair.** -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CriticalFK.P475

/-- Two bounded densities with the same integrals over the rectangles of a pair have the same integrals over all events of the pair. -/
theorem rect_all {Ω T T' : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace T'] {ν : Measure Ω} [IsFiniteMeasure ν] {W : Ω → T} {P : Ω → T'}
    {g1 g2 : Ω → ℝ≥0∞} (mW : AEMeasurable W ν) (mP : AEMeasurable P ν) (h1 : ∀ ω, g1 ω ≤ 1) (h2 : ∀ ω, g2 ω ≤ 1)
    (h : ∀ (B0 : Set T) (B1 : Set T'), MeasurableSet B0 → MeasurableSet B1 →
      ∫⁻ ω in W ⁻¹' B0 ∩ P ⁻¹' B1, g1 ω ∂ν = ∫⁻ ω in W ⁻¹' B0 ∩ P ⁻¹' B1, g2 ω ∂ν) {B : Set (T × T')} (mB : MeasurableSet B) :
    ∫⁻ ω in (fun ω => (W ω, P ω)) ⁻¹' B, g1 ω ∂ν = ∫⁻ ω in (fun ω => (W ω, P ω)) ⁻¹' B, g2 ω ∂ν := by
  have mV : AEMeasurable (fun ω => (W ω, P ω)) ν := mW.prodMk mP
  have fin : ∀ g : Ω → ℝ≥0∞, (∀ ω, g ω ≤ 1) → IsFiniteMeasure (ν.withDensity g) := fun g hg =>
    isFiniteMeasure_withDensity ((lintegral_mono hg).trans_lt (by rw [lintegral_one]; exact measure_lt_top _ _)).ne
  have := fin g1 h1
  have := fin g2 h2
  have val : ∀ (g : Ω → ℝ≥0∞) (S : Set (T × T')), MeasurableSet S →
      (ν.withDensity g).map (fun ω => (W ω, P ω)) S = ∫⁻ ω in (fun ω => (W ω, P ω)) ⁻¹' S, g ω ∂ν := fun g S mS => by
    rw [Measure.map_apply_of_aemeasurable (mV.mono_ac (withDensity_absolutelyContinuous _ _)) mS, withDensity_apply₀ _ (mV.nullMeasurableSet_preimage mS)]
  have e : (ν.withDensity g1).map (fun ω => (W ω, P ω)) = (ν.withDensity g2).map (fun ω => (W ω, P ω)) := by
    refine Measure.ext_prod fun {s t} ms mt => ?_
    rw [val _ _ (ms.prod mt), val _ _ (ms.prod mt)]
    exact h s t ms mt
  rw [← val g1 B mB, ← val g2 B mB, e]

end CriticalFK.P475
