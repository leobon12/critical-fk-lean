import CriticalFK.P193Checks
import CriticalFK.P189Length

/-! Checks on the prescribed sphere law: the sampling bind is measurable,
has mass one, retains the prescribed independent sphere/CLE base law, and
has precisely the conditional iid rectangle probabilities. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P193

theorem sphereSamplingLaw_probability : IsProbabilityMeasure S09.sphereSamplingLaw := by
  unfold S09.sphereSamplingLaw
  apply isProbabilityMeasure_bind P189.sampling_measurable.aemeasurable
  apply ae_of_all
  intro x
  have := P49.threeAreaMarks_probability (x.1.2 : Measure ST3.Sphere)
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2
    inferInstance

theorem sphereSampling_rectangle (A : Set (ST2.State × ST3.LoopCollection))
    (hA : MeasurableSet A) (B : Fin 3 → Set ST3.Sphere)
    (hB : ∀ i, MeasurableSet (B i)) :
    S09.sphereSamplingLaw (A ×ˢ Set.pi univ B) =
      ∫⁻ x in A, ∏ i, (x.1.2 : Measure ST3.Sphere) (B i)
        ∂((ST2.Pcrit : Measure ST2.State).prod
          (ST3.cle4Law : Measure ST3.LoopCollection)) := by
  rw [S09.sphereSamplingLaw,
    Measure.bind_apply (hA.prod (MeasurableSet.univ_pi hB))
      P189.sampling_measurable.aemeasurable, ← lintegral_indicator hA]
  apply lintegral_congr
  intro x
  rw [Measure.map_apply measurable_prodMk_left (hA.prod (MeasurableSet.univ_pi hB))]
  by_cases hx : x ∈ A
  · have hp : (fun p : Fin 3 → ST3.Sphere => (x, p)) ⁻¹'
        (A ×ˢ Set.pi univ B) = Set.pi univ B := by
      ext p
      simp [hx]
    rw [hp, indicator_of_mem hx, P49.threeAreaMarks_eq_pi]
    exact Measure.pi_pi (fun _ : Fin 3 => (x.1.2 : Measure ST3.Sphere)) B
  · have hp : (fun p : Fin 3 → ST3.Sphere => (x, p)) ⁻¹'
        (A ×ˢ Set.pi univ B) = ∅ := by
      ext p
      simp [hx]
    rw [hp, measure_empty, indicator_of_notMem hx]

theorem sphereSamplingLaw_fst : S09.sphereSamplingLaw.map Prod.fst =
    (ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection) := by
  ext A hA
  rw [Measure.map_apply measurable_fst hA]
  have h := sphereSampling_rectangle A hA (fun _ => univ) (fun _ => MeasurableSet.univ)
  have hp : Prod.fst ⁻¹' A = A ×ˢ (univ : Set (Fin 3 → ST3.Sphere)) := by
    ext p
    simp
  rw [hp]
  simpa only [Set.pi_univ, measure_univ, Finset.prod_const_one, lintegral_one,
    Measure.restrict_apply_univ] using h

end CriticalFK.P193
