import CriticalFK.P05Truncation
import CriticalFK.P05TorusArea

open MeasureTheory Filter Set MeasureTheory.Measure
open scoped ENNReal NNReal

namespace CriticalFK.P05

/-- U2.18-smallsets, uniformly over deterministic Borel sets and an
asymptotically tight family. Haar area is normalized to have total mass one.
Taking `l = ⊤` gives uniformity over the entire index family. -/
theorem stationary_small_sets
    {G Ω I : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Ω]
    (mH : Measure G) [IsAddHaarMeasure mH] [IsProbabilityMeasure mH]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : I → Ω → Measure G)
    (hV : ∀ i, Measurable (V i))
    (hstat : ∀ i t, P.map (fun ω => (V i ω).map (fun x => t + x)) = P.map (V i))
    (l : Filter I)
    (htight : ∀ η : ℝ≥0, 0 < η → ∃ R : ℝ≥0,
      ∀ᶠ i in l, P {ω | (R : ℝ≥0∞) < V i ω univ} ≤ η) :
    ∀ a η : ℝ≥0, 0 < a → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ᶠ i in l, ∀ B : Set G, MeasurableSet B → mH B ≤ δ →
        P {ω | (a : ℝ≥0∞) < V i ω B} ≤ η := by
  intro a η ha hη
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨R, hR⟩ := htight (η / 2) hη2
  let δ : ℝ≥0 := (η / 2 * a) / (R + 1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hR] with i hi
  intro B hB harea
  have hmul : R * δ ≤ (η / 2) * a := by
    calc
      R * δ ≤ (R + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) δ.2
      _ = (η / 2) * a := by
        dsimp [δ]
        rw [mul_div_cancel₀ _ (by positivity : R + 1 ≠ 0)]
  have hdiv : R * δ / a ≤ η / 2 := (div_le_iff₀ ha).2 hmul
  have hterm : (R : ℝ≥0∞) * mH B / a ≤ ((η / 2 : ℝ≥0) : ℝ≥0∞) := by
    calc
      _ ≤ (R : ℝ≥0∞) * (δ : ℝ≥0∞) / a := by gcongr
      _ = ((R * δ / a : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_div ha.ne', ENNReal.coe_mul]
      _ ≤ _ := by exact_mod_cast hdiv
  calc
    _ ≤ P {ω | (R : ℝ≥0∞) < V i ω univ} + (R : ℝ≥0∞) * mH B / a :=
      stationary_small_set_bound mH (hV i) (hstat i) R ha hB
    _ ≤ ((η / 2 : ℝ≥0) : ℝ≥0∞) + ((η / 2 : ℝ≥0) : ℝ≥0∞) := add_le_add hi hterm
    _ = (η : ℝ≥0∞) := by rw [← ENNReal.coe_add]; congr 1; exact add_halves η



/-- The flat-torus specialization, uniform over the entire family. -/
theorem torus_small_sets
    {Ω I : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (V : I → Ω → Measure Torus)
    (hV : ∀ i, Measurable (V i))
    (hstat : ∀ i t, P.map (fun ω => (V i ω).map (fun x => t + x)) = P.map (V i))
    (htight : ∀ η : ℝ≥0, 0 < η → ∃ R : ℝ≥0,
      ∀ i, P {ω | (R : ℝ≥0∞) < V i ω univ} ≤ η) :
    ∀ a η : ℝ≥0, 0 < a → 0 < η → ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ i, ∀ B : Set Torus, MeasurableSet B → torusArea B ≤ δ →
        P {ω | (a : ℝ≥0∞) < V i ω B} ≤ η := by
  have hT : ∀ η : ℝ≥0, 0 < η → ∃ R : ℝ≥0,
      ∀ᶠ i in (⊤ : Filter I), P {ω | (R : ℝ≥0∞) < V i ω univ} ≤ η := by
    simpa using htight
  simpa using stationary_small_sets torusArea P V hV hstat ⊤ hT


end CriticalFK.P05
