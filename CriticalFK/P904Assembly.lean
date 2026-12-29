import CriticalFK.P622Plan

/-! Assembly of the area transport and total-mass calculations for P622.Gap3. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P904
open S49 P622

/-- Identifying the pushed area and evaluating its total mass suffices; no
`InteriorCut` or field-identification hypothesis is used. -/
theorem gap3_of_areas
    (ha : ∀ (v : ValidInput) (c : ClosedCharts v) (s : Bool),
      ((pairDisk v s).2.1 : Measure ℂ).map (S08.closureExtension (c.e s)) =
        (v.x.2 : Measure ST3.Sphere).restrict (S08.sideDomain v.L s))
    (hm : ∀ (v : ValidInput) (_c : ClosedCharts v),
      ((pairDisk v false).2.1 : Measure ℂ) univ =
        ENNReal.ofReal (areaOf v.r)⁻¹ * mass 2 v.r.core.1) : Gap3 := by
  intro v c
  refine ⟨?_, ha v c⟩
  obtain ⟨_, _, _, _, _, _, hq, _⟩ := v.pair
  have he := congrArg (fun μ : Measure ST3.Sphere => μ univ) (ha v c false)
  rw [Measure.map_apply (P170.measurable_closureExtension _) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, hm v c] at he
  change v.q.1.2 = ((v.x.2 : Measure ST3.Sphere) (S08.sideDomain v.L false)).toReal
  have hn : 0 ≤ (areaOf v.r)⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
  rw [← he, hq, ENNReal.toReal_mul, ENNReal.toReal_ofReal hn]
  exact div_eq_inv_mul _ _

end CriticalFK.P904
