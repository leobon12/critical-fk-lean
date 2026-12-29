import CriticalFK.F10LatticeFourier
import Mathlib.Probability.Independence.CharacteristicFunction

/-! The characteristic function of a thinned word is the exact iid power. -/
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators
namespace CriticalFK.F10

theorem rawWordPMF_measure_eq_pi (n : ℕ) :
    (rawWordPMF n).toMeasure = Measure.pi (fun _ : Fin n => rawPMF.toMeasure) := by
  apply Measure.ext_of_singleton
  intro v
  rw [(rawWordPMF n).toMeasure_apply_singleton v (measurableSet_singleton _),
    Measure.pi_singleton]
  simp_rw [rawPMF.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  rfl

theorem displacement_latticeLaw_eq_map (n : ℕ) :
    latticeLaw (displacementPMF n) =
      (Measure.pi (fun _ : Fin n => rawPMF.toMeasure)).map
        (fun v : Fin n → ℤ => ∑ i, (v i : ℝ)) := by
  unfold latticeLaw displacementPMF
  rw [← PMF.toMeasure_map _ _ (measurable_of_countable _),
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _),
    rawWordPMF_measure_eq_pi]
  congr 1
  funext v
  simp [Function.comp_def, partialSum_end]

theorem raw_pi_coordinate_law (n : ℕ) (i : Fin n) :
    (Measure.pi (fun _ : Fin n => rawPMF.toMeasure)).map
        (fun v : Fin n → ℤ => (v i : ℝ)) = latticeLaw rawPMF := by
  change Measure.map ((fun z : ℤ => (z : ℝ)) ∘ (fun v : Fin n → ℤ => v i)) _ = _
  rw [← Measure.map_map (measurable_of_countable (fun z : ℤ => (z : ℝ)))
    (measurable_pi_apply i),
    (measurePreserving_eval (fun _ : Fin n => rawPMF.toMeasure) i).map_eq]
  rfl

theorem displacement_charFun (n : ℕ) (t : ℝ) :
    charFun (latticeLaw (displacementPMF n)) t = (charFun (latticeLaw rawPMF) t) ^ n := by
  rw [displacement_latticeLaw_eq_map]
  have hind : iIndepFun (fun (i : Fin n) (v : Fin n → ℤ) => (v i : ℝ))
      (Measure.pi (fun _ : Fin n => rawPMF.toMeasure)) :=
    iIndepFun_pi (fun _ => (measurable_of_countable (fun z : ℤ => (z : ℝ))).aemeasurable)
  have h := hind.charFun_map_fun_sum_eq_prod
    (fun _ => (measurable_of_countable _).aemeasurable)
  have ht := congrFun h t
  simpa only [raw_pi_coordinate_law, Finset.prod_apply, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] using ht

theorem displacement_pointMass_le_charFun_power (n : ℕ) (y : ℤ) :
    (wordMass rawWeight n (fun v => partialSum v n = y)).toReal ≤
      (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi,
        ‖charFun (latticeLaw rawPMF) t‖ ^ n := by
  simpa only [displacement_charFun, norm_pow] using displacement_pointMass_le_fourier n y

end CriticalFK.F10
